module

public import Orchard.Discriminant
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Three-vector frames and the polar characterisation of a smooth flex. -/
@[expose] public section
noncomputable section
namespace Orchard
open PencilPoly

def Frame (u v w : Hom) : Hom →ₗ[ℝ] Hom where
  toFun p := p.1 • u + p.2.1 • v + p.2.2 • w
  map_add' p q := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' t p := by simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    RingHom.id_apply,smul_add,smul_smul]

lemma frame_apply (u v w : Hom) (p : Hom) :
    Frame u v w p = p.1 • u + p.2.1 • v + p.2.2 • w := rfl

lemma independent_three (u v w : Hom) (hu : u ≠ 0) (hv : ∀ t : ℝ, v ≠ t • u)
    (hw : ¬spans u v w) : Function.Bijective (Frame u v w) := by
  suffices h : Function.Injective (Frame u v w) from
    ⟨h,LinearMap.injective_iff_surjective.mp h⟩
  rw [injective_iff_map_eq_zero]
  rintro ⟨a,b,c⟩ he
  change a • u + b • v + c • w = 0 at he
  have hc : c = 0 := by
    by_contra h
    apply hw
    refine ⟨-(c⁻¹*a),-(c⁻¹*b),?_⟩
    have hh := congrArg (fun p : Hom => c⁻¹ • p) he
    simp only [smul_add,inv_smul_smul₀ h,smul_zero,smul_smul] at hh
    rw [add_comm,add_eq_zero_iff_eq_neg] at hh
    rw [hh,neg_smul,neg_smul,neg_add]
  rw [hc,zero_smul,add_zero] at he
  have hb : b = 0 := by
    by_contra h
    apply hv (-(b⁻¹*a))
    have hh := congrArg (fun p : Hom => b⁻¹ • p) he
    simp only [smul_add,inv_smul_smul₀ h,smul_zero,smul_smul] at hh
    rw [add_comm,add_eq_zero_iff_eq_neg] at hh
    rw [hh,neg_smul]
  rw [hb,zero_smul,add_zero] at he
  have ha := (smul_eq_zero.mp he).resolve_right hu
  rw [ha,hb,hc]
  rfl

lemma outside_pair (u v : Hom) : ∃ w : Hom, ¬spans u v w := by
  by_contra! h
  have hs : Function.Surjective (Frame u v 0) := by
    intro w
    obtain ⟨a,b,he⟩ := h w
    exact ⟨(a,b,0),by simp [frame_apply,he]⟩
  have h0 := LinearMap.injective_iff_surjective.mpr hs
    (show Frame u v 0 (0,0,1) = Frame u v 0 0 by simp [frame_apply])
  exact one_ne_zero (congrArg (fun p : Hom => p.2.2) h0 : (1:ℝ) = 0)

lemma polar_self (F : CubicForm) (u : Hom) : polar F u u = 3*F.eval u := by
  unfold polar CubicForm.eval
  ring

lemma eval_smul (F : CubicForm) (u : Hom) (a : ℝ) :
    F.eval (a • u) = a^3 * F.eval u := by
  simpa using expand_cubic F u u a 0

lemma eval_polar (F : CubicForm) (u v : Hom) :
    polar F u v = (F.eval (u+v) - F.eval (u-v) - 2 * F.eval v)/2 := by
  have h := expand_cubic F u v 1 1
  have h' := expand_cubic F u v 1 (-1)
  simp only [one_smul,neg_smul,← sub_eq_add_neg] at h h'
  rw [h,h']
  ring

lemma frame_eval (F : CubicForm) (u v w : Hom) (x y z : ℝ) :
    F.eval (Frame u v w (x,y,z)) =
      x^3*F.eval u + y^3*F.eval v + z^3*F.eval w +
      x^2*y*polar F u v + x*y^2*polar F v u +
      x^2*z*polar F u w + x*z^2*polar F w u +
      y^2*z*polar F v w + y*z^2*polar F w v + x*y*z*mixed F u v w := by
  rw [frame_apply, ← one_smul ℝ (x • u + y • v),expand_cubic,
    expand_cubic,polar_split,polar_target]
  ring

def HasFlex (F : CubicForm) : Prop :=
  ∃ o x z : Hom, o ≠ 0 ∧ F.eval o = 0 ∧ polar F o z ≠ 0 ∧
    polar F o x = 0 ∧ polar F x o = 0 ∧ F.eval x ≠ 0

lemma flex_of_independent {F : CubicForm} (hF : F.irred) {o x z : Hom}
    (ho : o ≠ 0) (hf : F.eval o = 0) (hz : polar F o z ≠ 0)
    (hx : polar F o x = 0) (hx' : polar F x o = 0)
    (hne : ∀ t : ℝ, x ≠ t • o) : HasFlex F := by
  refine ⟨o,x,z,ho,hf,hz,hx,hx',?_⟩
  intro he
  obtain ⟨a,b,hab⟩ := hF o x ho hne
  apply hab
  rw [expand_cubic,hf,hx,hx',he]
  ring

end Orchard
