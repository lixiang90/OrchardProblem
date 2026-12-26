module

public import Orchard.Complete
public import Orchard.Small
public import Orchard.Extensions

/-! A certified window for the least cutoff and necessary conditions for
any additional exceptions above the largest of the four witnessed sizes. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical

theorem least_cutoff :
    ∃ k : ℕ, IsLeast {i : ℕ | OrchardFrom i} k ∧ 20 ≤ k ∧ k ≤ 6592 := by
  have h : ∃ i, OrchardFrom i := ⟨n₀,orchard⟩
  refine ⟨Nat.find h,⟨Nat.find_spec h,?_⟩,cutoff_twenty (Nat.find_spec h),?_⟩
  · intro i hi
    exact Nat.find_min' h hi
  exact Nat.find_min' h (show OrchardFrom 6592 from orchard)

theorem possible_exception {P : Finset Point} (hn : 20 ≤ P.card)
    (ht : orchardNumber P.card < N P 3) :
    P.card ≤ 6591 ∧
    (∀ A ⊆ P, CosetModel A → P.card < 2*(P \ A).card + 18) ∧
    (∀ F : CubicForm, F.irred → 24 ≤ P.card → regularPart P F ≠ P) ∧
    (∀ F : CubicForm, F.irred → P.card < 26*((P \ onCubic P F).card+1)+96) := by
  have he : ∀ A ⊆ P, CosetModel A → P.card < 2*(P \ A).card + 18 := by
    intro A ha hm
    exact lt_of_not_ge fun hh => ht.not_ge (coset_extension ha hm hh)
  refine ⟨?_,he,?_,?_⟩
  · by_contra! H
    exact ht.not_ge (orchard P H)
  · intro F hf h₁ e
    exact ht.not_ge (smooth_bound hf e h₁)
  intro F hf
  by_contra! hh
  have hc := extremal_near cubic_law
    (show AlmostCubic P (P \ onCubic P F).card from ⟨F,hf,le_rfl⟩) hh ht.le
  have := he P (Subset.refl _) hc
  simp at this
  omega

end Orchard
