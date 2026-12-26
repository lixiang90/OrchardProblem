module

public import Orchard.SingularFlex
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-! Passage from a trilinear tensor to a real Weierstrass equation.
No discriminant assumption is imposed on the Weierstrass equation. -/
@[expose] public section
noncomputable section
namespace Orchard.WS
open PencilPoly WeierstrassCurve

abbrev Curve := WeierstrassCurve.Affine ℝ

def equation (W : Curve) (p : Hom) :=
  let x := p.1
  let y := p.2.1
  let z := p.2.2
  y^2*z + W.a₁*x*y*z + W.a₃*y*z^2 - (x^3 + W.a₂*x^2*z + W.a₄*x*z^2 + W.a₆*z^3)

def diff (W : Curve) (u v : Hom) :=
  (equation W (u+v) - equation W (u-v) - 2*equation W v)/2

structure Normal (F : CubicForm) (W : Curve) where
  M : Hom ≃ₗ[ℝ] Hom
  scale : ℝ
  nz : scale ≠ 0
  eq : ∀ v, F.eval (M v) = scale * equation W v

variable {F : CubicForm} {W : Curve}

/-- Choosing a flex and a direction along its tangent gives the two
basis vectors on the new line at infinity. -/
theorem normal_form (hF : F.irred) : ∃ W : Curve, Nonempty (Normal F W) := by
  obtain ⟨o,x,z,ho,hf,hz,ht,ht',hx⟩ := real_flex hF
  let w := (-F.eval x / polar F o z) • z
  have he : polar F o w = -F.eval x := by
    unfold w
    simp only [polar,map_smul,LinearMap.smul_apply,smul_eq_mul] at hz ⊢
    field_simp
    ring
  have hi : ∀ t : ℝ, x ≠ t • o := by
    intro t e
    apply hx
    rw [e,eval_smul,hf,mul_zero]
  have hb := tangent_frame hf ho hi ht (show polar F o w ≠ 0 by rw [he]; exact neg_ne_zero.mpr hx)
  let M := (Frame x o w)
  have h : Function.Injective M := by
    intro p q h
    have h' : Frame o x w (p.2.1,p.1,p.2.2) = Frame o x w (q.2.1,q.1,q.2.2) := by
      simp only [M,frame_apply] at h ⊢
      rwa [add_comm (p.2.1 • o),add_comm (q.2.1 • o)]
    have hh := hb.1 h'
    simp only [Prod.mk.injEq] at hh
    exact Prod.ext hh.2.1 (Prod.ext hh.1 hh.2.2)
  let W : Curve := ⟨-mixed F x o w/F.eval x,polar F x w/F.eval x,
    -polar F w o/F.eval x,polar F w x/F.eval x,F.eval w/F.eval x⟩
  refine ⟨W,⟨⟨LinearEquiv.ofBijective M ⟨h,LinearMap.injective_iff_surjective.mp h⟩,
    -F.eval x,neg_ne_zero.mpr hx,?_⟩⟩⟩
  rintro ⟨a,b,c⟩
  change F.eval (Frame x o w (a,b,c)) = _
  rw [frame_eval,hf,ht,ht',he]
  simp only [W,equation]
  field_simp
  ring

lemma Normal.derivative (D : Normal F W) (u v : Hom) :
    polar F (D.M u) (D.M v) = D.scale * diff W u v := by
  rw [eval_polar,← map_add,← map_sub]
  rw [D.eq,D.eq,D.eq,diff]
  ring

def aff (x y : ℝ) : Hom := (x,y,1)
def inf : Hom := (0,1,0)

def dx (W : Curve) (x y : ℝ) := W.a₁*y-(3*x^2+2*W.a₂*x+W.a₄)
def dy (W : Curve) (x y : ℝ) := y-W.negY x y

lemma aff_eq {x y : ℝ} : equation W (aff x y) = 0 ↔ W.Equation x y := by
  rw [Affine.equation_iff]
  simp [aff,equation,sub_eq_zero]

lemma aff_diff {x y : ℝ} (h : W.Equation x y) (u : Hom) :
    diff W (aff x y) u =
    dx W x y*(u.1-x*u.2.2) + dy W x y*(u.2.1-y*u.2.2) := by
  rw [Affine.equation_iff] at h
  simp only [diff,aff,equation,dx,dy,Affine.negY,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub]
  linear_combination 3*u.2.2*h

lemma inf_diff (W : Curve) (u : Hom) : diff W inf u = u.2.2 := by
  simp only [diff,inf,equation,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  ring

lemma nonsing_iff {x y : ℝ} (h : W.Equation x y) :
    W.Nonsingular x y ↔ ∃ u : Hom, diff W (aff x y) u ≠ 0 := by
  rw [Affine.nonsingular_iff,and_iff_right h]
  change W.a₁*y ≠ _ ∨ y ≠ W.negY x y ↔ _
  constructor
  · rintro (h'|h')
    · exact ⟨(1,0,0),by simpa [aff_diff h,dx,sub_ne_zero] using h'⟩
    · exact ⟨(0,1,0),by simpa [aff_diff h,dy,sub_ne_zero] using h'⟩
  · rintro ⟨v,hv⟩
    by_contra! he
    apply hv
    rw [aff_diff h,dx,dy,sub_eq_zero.mpr he.1,sub_eq_zero.mpr he.2]
    ring

end Orchard.WS
