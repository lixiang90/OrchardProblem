module

public import Orchard.GroupLaw
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Elementary elimination on the affine part of a Weierstrass cubic.
The second cubic reduces to a linear polynomial in y. Its norm in the
quadratic function field has degree at most nine. -/
@[expose] public section
noncomputable section
namespace Orchard.WS
open Polynomial PencilPoly
variable {F G : CubicForm} {W : Curve}

def lin (W : Curve) : ℝ[X] := C W.a₁ * X + C W.a₃
def rhs (W : Curve) : ℝ[X] := X^3 + (C W.a₂ * X^2 + C W.a₄ * X + C W.a₆)
def delta (W : Curve) : ℝ[X] := C 4 * rhs W + lin W ^ 2

lemma rhs_deg (W : Curve) : (rhs W).natDegree = 3 := by
  have h : (C W.a₂*X^2+C W.a₄*X+C W.a₆).natDegree ≤ 2 := by compute_degree
  rw [rhs,natDegree_add_eq_left_of_natDegree_lt (by simpa using Nat.lt_succ_of_le h)]
  simp

lemma delta_deg (W : Curve) : (delta W).natDegree = 3 := by
  have h : (lin W ^ 2).natDegree ≤ 2 := by unfold lin; compute_degree
  have he : (C 4 * rhs W).natDegree = 3 := by
    rw [natDegree_C_mul (by norm_num : (4:ℝ) ≠ 0),rhs_deg]
  exact (natDegree_add_eq_left_of_natDegree_lt (h.trans_lt (by omega))).trans he

def elim (W : Curve) (a b : ℝ[X]) :=
  (2*a-lin W*b)^2 - delta W * b^2

lemma elim_degrees {a b : ℝ[X]} (ha : a.natDegree ≤ 4) (hb : b.natDegree ≤ 3) :
    (elim W a b).natDegree ≤ 9 := by
  have hl : (lin W).natDegree ≤ 1 := by unfold lin; compute_degree
  have ht : (2*a-lin W*b).natDegree ≤ 4 := by
    apply (natDegree_sub_le _ _).trans
    refine max_le ?_ ((natDegree_mul_le).trans (by omega))
    exact natDegree_mul_le.trans (by simpa)
  apply (natDegree_sub_le _ _).trans
  simp only [natDegree_pow,max_le_iff]
  exact ⟨by omega,natDegree_mul_le.trans (by rw [delta_deg,natDegree_pow]; omega)⟩

lemma elim_eq_zero {a b : ℝ[X]} (he : elim W a b = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · rw [elim,hb] at he
    have ha : (2:ℝ[X])*a = 0 := by simpa using he
    exact ⟨(mul_eq_zero.mp ha).resolve_left two_ne_zero,hb⟩
  have hδ : delta W ≠ 0 := fun e => by have h := delta_deg W; simp [e] at h
  have h := congrArg natDegree (sub_eq_zero.mp he)
  rw [natDegree_mul hδ (pow_ne_zero 2 hb),delta_deg,natDegree_pow,natDegree_pow] at h
  omega

lemma elim_root {x y : ℝ} (he : equation W (aff x y) = 0)
    {a b : ℝ[X]} (h : a.eval x + b.eval x * y = 0) : (elim W a b).eval x = 0 := by
  have hh : y^2+(lin W).eval x*y-(rhs W).eval x = 0 := by
    simp only [equation,aff] at he
    simp only [lin,rhs,eval_add,eval_mul,eval_pow,eval_C,eval_X]
    linear_combination he
  simp only [elim,delta,eval_sub,eval_pow,eval_mul,eval_add,eval_C,eval_ofNat]
  linear_combination 4*(a.eval x-b.eval x*y-(lin W).eval x*b.eval x)*h + 4*b.eval x^2*hh

/-- Coefficients of a general second cubic, before and after division. -/
structure Rem (W : Curve) (H : CubicForm) where
  a : ℝ[X]
  b : ℝ[X]
  da : a.natDegree ≤ 4
  db : b.natDegree ≤ 3
  db_inf : H.eval inf = 0 → b.natDegree ≤ 2
  r : ℝ
  s : ℝ
  t : ℝ
  eq : ∀ x y, H.eval (aff x y) = a.eval x + b.eval x*y + (r*x+s*y+t)*equation W (aff x y)

set_option maxHeartbeats 1000000 in
lemma remainder (W : Curve) (H : CubicForm) : Nonempty (Rem W H) := by
  let a := H.eval unitX
  let b := H.eval unitY
  let c := H.eval unitZ
  let d := polar H unitX unitY
  let e := polar H unitY unitX
  let f := polar H unitX unitZ
  let g := polar H unitZ unitX
  let i := polar H unitY unitZ
  let j := polar H unitZ unitY
  let k := mixed H unitX unitY unitZ
  let T := C (e-b*W.a₁)*X + C (i-b*W.a₃)
  let A := C a*X^3 + C f*X^2 + C g*X + C c + T*rhs W
  let B := C d*X^2 + C k*X + C j + C b*rhs W - T*lin W
  refine ⟨⟨A,B,?_,?_,?_,e-b*W.a₁,b,i-b*W.a₃,?_⟩⟩
  · unfold A T rhs
    compute_degree
  · unfold B T rhs lin
    compute_degree
  · intro he
    have hb : b = 0 := he
    unfold B T lin
    rw [hb]
    simp only [map_zero,zero_mul,add_zero]
    compute_degree
  intro x y
  have hh := frame_eval H unitX unitY unitZ x y 1
  rw [show Frame unitX unitY unitZ (x,y,1) = aff x y by
    ext <;> simp [frame_apply,unitX,unitY,unitZ,aff]] at hh
  rw [hh]
  simp only [A,B,T,a,b,c,d,e,f,g,i,j,k,lin,rhs,equation,aff,eval_add,eval_sub,eval_mul,
    eval_X,eval_pow,eval_C]
  ring

end Orchard.WS
