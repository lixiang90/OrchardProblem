module

public import Orchard.Frame
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Complex.BranchLogRoot

/-! A planar odd-map lemma. Pull a continuous nonzero function back to a
disk, take a continuous square root and compare its values at antipodes. -/
@[expose] public section
noncomputable section
namespace Orchard
open Real

lemma odd_circle (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (ho : ∀ p : ℝ × ℝ, p.1^2+p.2^2=1 → f (-p) = -f p) :
    ∃ p : ℝ × ℝ, p.1^2+p.2^2=1 ∧ f p = 0 := by
  let c : ℝ → ℝ × ℝ := fun t => (cos t,sin t)
  have hc : ∀ t, (c t).1^2 + (c t).2^2 = 1 := fun t => cos_sq_add_sin_sq t
  have hh : (f ∘ c) π = - (f ∘ c) 0 := by
    rw [Function.comp_apply, Function.comp_apply, ← ho (c 0) (hc 0)]
    simp [c]
  have h : 0 ∈ Set.uIcc ((f ∘ c) 0) ((f ∘ c) π) := by
    rw [hh,Set.mem_uIcc]
    rcases le_total ((f ∘ c) 0) 0 with h|h
    · exact Or.inl ⟨h,neg_nonneg.mpr h⟩
    · exact Or.inr ⟨neg_nonpos.mpr h,h⟩
  obtain ⟨t,_,ht⟩ := intermediate_value_uIcc
    (hf.comp (show Continuous c by unfold c; fun_prop)).continuousOn h
  exact ⟨c t,hc t,ht⟩

private lemma cross_root {z w : ℂ} (hz : z ≠ 0) (he : w^2 = -z^2) :
    z.re*w.im-z.im*w.re ≠ 0 := by
  have h : w^2 = (Complex.I*z)^2 := by rw [he,mul_pow,Complex.I_sq,neg_one_mul]
  have hp : 0 < z.re^2 + z.im^2 := by
    by_cases hr : z.re = 0
    · have hi : z.im ≠ 0 := fun e => hz (Complex.ext hr e)
      nlinarith [sq_pos_of_ne_zero hi]
    nlinarith [sq_pos_of_ne_zero hr,sq_nonneg z.im]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e <;> rw [e] <;>
    simp only [Complex.neg_im,Complex.neg_re,Complex.mul_im,Complex.mul_re,Complex.I_re,
      Complex.I_im] <;> nlinarith

/-- Two continuous odd real functions in three variables have a common
nonzero zero. Only the part of the functions on an embedded disk is used. -/
theorem common_odd (f g : Hom → ℝ) (hf : Continuous f) (hg : Continuous g)
    (of' : ∀ u, f (-u) = -f u) (og : ∀ u, g (-u) = -g u) :
    ∃ u : Hom, u ≠ 0 ∧ f u = 0 ∧ g u = 0 := by
  by_contra! no
  let u : ℝ × ℝ → Hom := fun p => (p.1,p.2,1-(p.1^2+p.2^2))
  have hu : Continuous u := by unfold u; fun_prop
  have hu' : ∀ p, u p ≠ 0 := by
    rintro ⟨x,y⟩ h
    simp [u] at h
    obtain ⟨rfl,rfl,h⟩ := h
    norm_num at h
  let h : ℝ × ℝ → ℂ := fun p => ↑(f (u p)) + ↑(g (u p)) * Complex.I
  have hn : ∀ p, h p ≠ 0 := by
    intro p he
    have h₁ := congrArg Complex.re he
    have h₂ := congrArg Complex.im he
    simp [h] at h₁ h₂
    exact no (u p) (hu' p) h₁ h₂
  have hc : Continuous h := by unfold h; fun_prop
  have hs : IsSimplyConnected (Set.univ : Set (ℝ × ℝ)) := by
    let := (convex_univ (𝕜 := ℝ) (E := ℝ × ℝ)).contractibleSpace Set.univ_nonempty
    unfold IsSimplyConnected
    infer_instance
  obtain ⟨q,hq,he⟩ := Complex.exists_continuousOn_pow_eq hs isOpen_univ hc.continuousOn
    (by rintro ⟨p,_,e⟩; exact hn p e) (show (2:ℕ) ≠ 0 by decide)
  rw [continuousOn_univ] at hq
  let d := fun p => (q p).re*(q (-p)).im - (q p).im*(q (-p)).re
  have hd : Continuous d := by unfold d; fun_prop
  have hd' : ∀ p : ℝ × ℝ, p.1^2+p.2^2=1 → d (-p) = -d p := by
    intro p _
    unfold d
    rw [neg_neg]
    ring
  obtain ⟨p,hp,hz⟩ := odd_circle d hd hd'
  have hp' : u (-p) = -u p := by simp [u,hp]
  have hq' : q p ≠ 0 := by
    intro e
    apply hn p
    rw [← he p,e]
    norm_num
  apply cross_root (w := q (-p)) hq' _ hz
  rw [he (-p),he p]
  simp [h,hp',of',og,add_comm]

end Orchard
