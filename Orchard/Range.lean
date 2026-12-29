module

public import Orchard.Complete
public import Orchard.IncidenceTests
public import Orchard.Edits
public import Orchard.Nearby

/-! A certified window for the least cutoff and necessary conditions for
any additional exceptions above the largest of the four witnessed sizes. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical

theorem least_cutoff :
    ∃ k : ℕ, IsLeast {i : ℕ | OrchardFrom i} k ∧ 20 ≤ k ∧ k ≤ 794 := by
  have h : ∃ i, OrchardFrom i := ⟨n₀,orchard⟩
  refine ⟨Nat.find h,⟨Nat.find_spec h,?_⟩,cutoff_twenty (Nat.find_spec h),?_⟩
  · intro i hi
    exact Nat.find_min' h hi
  exact Nat.find_min' h (show OrchardFrom 794 from orchard)

theorem possible_exception {P : Finset Point} (hn : 20 ≤ P.card)
    (ht : orchardNumber P.card < N P 3) :
    P.card ≤ 793 ∧
    (∀ F : CubicForm, onCubic P F ≠ P) ∧
    (∀ F : CubicForm, F.irred → P.card < 10*(P \ onCubic P F).card+32) ∧
    (∀ F : CubicForm, ¬ F.irred → P.card < 7*(P \ onCubic P F).card+16) ∧
    (∀ A ⊆ P, CosetModel A → P.card < 2*(P \ A).card + 18) ∧
    (∀ X, CosetModel X →
      let d := (X \ P).card
      let e := (P \ X).card
      (d+2*e)*P.card < d*d+12*d+7*d*e+4*e*e+36*e) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · by_contra! H
    exact ht.not_ge (orchard P H)
  · exact fun F he => ht.not_ge (all_cubics F he hn)
  · exact fun _ hi => lt_of_not_ge fun h => ht.not_ge (near_irreducible hi h)
  · exact fun _ hi => lt_of_not_ge fun h => ht.not_ge (near_reducible hi h)
  · exact fun _ ha hm => lt_of_not_ge fun h => ht.not_ge (coset_extension ha hm h)
  exact fun _ hm => lt_of_not_ge fun h => ht.not_ge (edited_coset hm (by omega) h)

/-- Above 19 the only size still open beyond 791 is 793. -/
theorem possible_sizes {P : Finset Point} (hn : 20 ≤ P.card)
    (ht : orchardNumber P.card < N P 3) :
    P.card ∈ Finset.Icc 20 791 ∨ P.card = 793 := by
  have := (possible_exception hn ht).1
  have hne : P.card ≠ 792 := fun he => ht.not_ge (Edge.at792 P he)
  rw [mem_Icc]
  omega

end Orchard
