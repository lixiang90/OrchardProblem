module

public import Orchard.CubicParam
public import Mathlib.Topology.Order.IntermediateValue

/-! Exact, integer-only tests for incidences of algebraic points. An interval
can certify a strict inequality. Equalities always use a polynomial identity. -/
@[expose] public section
namespace Orchard.Cert

structure Root where
  cubic : Bool
  x : ℤ
  y : ℤ

def pent : Root := ⟨false,236068,55728⟩
def hept : Root := ⟨true,384043,147489⟩

def Valid (r : Root) (t : ℝ) : Prop :=
  |1000000*t-r.x| ≤ 1 ∧ |1000000*t^2-r.y| ≤ 1 ∧
    (if r.cubic then t^3+9*t^2-t-1=0 else t^2+4*t-1=0)

lemma pent_valid : ∃ t, Valid pent t := by
  let f : ℝ → ℝ := fun t => t^2+4*t-1
  have h := intermediate_value_Icc (f := f)
    (show (2360679:ℝ)/10000000 ≤ 2360680/10000000 by norm_num)
    (by unfold f; fun_prop)
  obtain ⟨t,⟨h₁,h₂⟩,he⟩ := h (show 0 ∈ Set.Icc _ _ by norm_num [f,Set.mem_Icc])
  refine ⟨t,?_,?_,he⟩
  · norm_num [pent,abs_le]; constructor <;> linarith
  · change t^2+4*t-1=0 at he
    norm_num [pent,abs_le]; constructor <;> linarith

lemma hept_valid : ∃ t, Valid hept t := by
  let f : ℝ → ℝ := fun t => t^3+9*t^2-t-1
  have h := intermediate_value_Icc (f := f)
    (show (3840429:ℝ)/10000000 ≤ 3840430/10000000 by norm_num)
    (by unfold f; fun_prop)
  obtain ⟨t,⟨h₁,h₂⟩,he⟩ := h (show 0 ∈ Set.Icc _ _ by norm_num [f,Set.mem_Icc])
  refine ⟨t,?_,?_,he⟩
  · norm_num [hept,abs_le]; constructor <;> linarith
  · have ht : 0 ≤ t := by linarith
    have h₃ := mul_self_le_mul_self (by norm_num) h₁
    have h₄ := mul_self_le_mul_self ht h₂
    norm_num [hept,abs_le]; constructor <;> nlinarith

abbrev Lin := ℤ × ℤ
abbrev Quad := ℤ × ℤ × ℤ
abbrev Poly := ℤ × ℤ × ℤ × ℤ
abbrev Vec := Lin × Lin × Lin

def reduce (r : Root) (v : Poly) : Quad :=
  let (a,b,c,d) := v
  if r.cubic then (a+d,b+d,c-9*d) else (a+c-4*d,b-4*c+17*d,0)

def test (r : Root) (v : Poly) (zero : Bool) : Bool :=
  let (a,b,c) := reduce r v
  if zero then (a == 0 && b == 0 && c == 0)
  else decide (|b| + |c| < |1000000*a+r.x*b+r.y*c|)

def minor (a b c d : Lin) : Quad :=
  (a.1*b.1-c.1*d.1, a.1*b.2+a.2*b.1-c.1*d.2-c.2*d.1, a.2*b.2-c.2*d.2)

def mul (a : Lin) (b : Quad) : Poly :=
  (a.1*b.1,a.1*b.2.1+a.2*b.1,a.1*b.2.2+a.2*b.2.1,a.2*b.2.2)

def det (p q s : Vec) : Poly :=
  mul s.1 (minor p.2.1 q.2.2 p.2.2 q.2.1) +
  mul s.2.1 (minor p.2.2 q.1 p.1 q.2.2) +
  mul s.2.2 (minor p.1 q.2.1 p.2.1 q.1)

noncomputable section
def lin (a : Lin) (t : ℝ) := (a.1 : ℝ) + a.2*t
def quad (v : Quad) (t : ℝ) := (v.1 : ℝ) + v.2.1*t + v.2.2*t^2
def poly (v : Poly) (t : ℝ) := (v.1 : ℝ) + v.2.1*t + v.2.2.1*t^2 + v.2.2.2*t^3
variable {r : Root} {t : ℝ}

lemma reduce_spec (h : Valid r t) (v : Poly) : poly v t = quad (reduce r v) t := by
  obtain ⟨_,_,h⟩ := h
  rcases v with ⟨a,b,c,d⟩
  unfold reduce
  dsimp only
  split <;> rename_i e <;> simp [quad,poly,e] at h ⊢
  · linear_combination (d : ℝ) * h
  · linear_combination ((c : ℝ) + d*(t-4)) * h

lemma apart (h : Valid r t) (a b c : ℤ)
    (he : |b| + |c| < |1000000*a+r.x*b+r.y*c|) : quad (a,b,c) t ≠ 0 := by
  intro hz
  simp only [quad] at hz
  have hx : |(b:ℝ)| + |(c:ℝ)| < |1000000*(a:ℝ)+r.x*b+r.y*c| := by exact_mod_cast he
  have eq : 1000000*(a:ℝ)+r.x*b+r.y*c =
      (r.x-1000000*t)*b + (r.y-1000000*t^2)*c := by linear_combination 1000000*hz
  rw [eq] at hx
  apply hx.not_ge
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_sub_comm,abs_sub_comm (r.y:ℝ)]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) h.1)
    (mul_le_of_le_one_left (abs_nonneg _) h.2.1)

lemma test_spec (h : Valid r t) {v : Poly} {b : Bool} (ht : test r v b = true) :
    poly v t = 0 ↔ b = true := by
  rw [reduce_spec h]
  unfold test at ht
  generalize reduce r v = w at *
  rcases w with ⟨a,y,z⟩
  cases b
  · simp only [Bool.false_eq_true,ite_false,decide_eq_true_eq] at ht
    exact iff_of_false (apart h a y z ht) Bool.false_ne_true
  simp at ht
  simp [quad,ht.1.1,ht.1.2,ht.2]

def point (p : Vec) (t : ℝ) : Point :=
  (lin p.1 t / lin p.2.2 t, lin p.2.1 t / lin p.2.2 t)

set_option maxHeartbeats 1000000 in
lemma area_spec {p q s : Vec} (hp : lin p.2.2 t ≠ 0) (hq : lin q.2.2 t ≠ 0)
    (hs : lin s.2.2 t ≠ 0) :
    area (point p t) (point q t) (point s t) = 0 ↔ poly (det p q s) t = 0 := by
  have key : area (point p t) (point q t) (point s t) *
      (lin p.2.2 t * lin q.2.2 t * lin s.2.2 t) = poly (det p q s) t := by
    unfold point area
    dsimp only
    field_simp
    simp only [poly,det,mul,minor,lin,Prod.fst_add,Prod.snd_add]
    push_cast
    ring
  rw [← key,mul_eq_zero,or_iff_left (mul_ne_zero (mul_ne_zero hp hq) hs)]
end
end Orchard.Cert
