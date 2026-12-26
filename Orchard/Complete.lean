module

public import Orchard.LocalCover
public import Orchard.GroupLaw
public import Orchard.Cosets

/-! Green–Tao, Theorem 1.3, with a sufficient explicit threshold.
Neither a structure theorem nor a group law is an argument to these results. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset

/-- The K = 1 trichotomy needed for the orchard problem. -/
theorem proposition_5_3_weak (P : Finset Point) (ho : N P 2 ≤ P.card) :
    AlmostCubic P (2^75) ∨ LineCover P (2^64) (P.card / 2 + 2^76) ∨
      LineCover P (2^16) (2^87) :=
  intermediate P ho

/-- The numerical form, using natural-number division. -/
theorem orchard : OrchardFrom n₀ := orchard_of_intermediate intermediate

/-- Theorem 1.3 in the notation of the paper. No general-position assumption. -/
theorem theorem_1_3 (P : Finset (ℝ × ℝ)) (hn : 2^134 ≤ P.card) :
    N P 3 ≤ ⌊(P.card : ℝ) * (P.card - 3) / 6⌋₊ + 1 :=
  orchard_real_of_inputs intermediate cubic_law P hn

theorem orchard_real (P : Finset Point) (hn : 2^134 ≤ P.card) :
    N P 3 ≤ ⌊(P.card : ℝ) * (P.card - 3) / 6⌋₊ + 1 :=
  theorem_1_3 P hn

/-- The upper bound is attained at every size above the threshold. -/
theorem orchard_max (n : ℕ) (hn : 2^134 ≤ n) :
    IsGreatest {t | ∃ P : Finset Point, P.card = n ∧ N P 3 = t} (orchardNumber n) :=
  orchard_max_of_inputs intermediate cubic_law n hn

theorem orchard_exact (n : ℕ) (hn : 2^134 ≤ n) :
    IsGreatest {t | ∃ P : Finset (ℝ × ℝ), P.card = n ∧ N P 3 = t}
      (⌊(n : ℝ) * (n - 3) / 6⌋₊ + 1) := by
  rw [← floor_real _ ((show 3 ≤ 2^134 by decide).trans hn)]
  exact orchard_max n hn

variable {P : Finset Point}

theorem extremal_coset (hn : 2^134 ≤ P.card)
    (ht : orchardNumber P.card ≤ N P 3) : CosetModel P :=
  extremal_coset_of_inputs intermediate cubic_law hn ht

theorem extremal_iff (hn : 2^134 ≤ P.card) :
    N P 3 = orchardNumber P.card ↔ CosetModel P ∧ N P 2 < P.card :=
  extremal_iff_of_inputs intermediate cubic_law hn

end Orchard
