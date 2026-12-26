module

public import Orchard.Refine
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

/-- The threshold from an average of at most k covering cubics per centre. -/
theorem Competitive.exact {P : Finset Point} {k : ℕ} (h : Competitive P)
    (hs : CoverBudget P k) (hk : 29 ≤ k) (hn : (9*k+18)*k ≤ P.card) :
    CosetModel P ∧ N P 3 = orchardNumber P.card := by
  have hm : 26*(9*k+11+1)+96 ≤ P.card := by
    nlinarith only [hk,hn,Nat.mul_le_mul_left k hk]
  have hc := extremal_near cubic_law (concentrated h hs hk hn) hm h.2
  have he := floor_lower h.1 h.2
  have hh := general_bound P
  have := h.1
  exact ⟨hc,(coset_equality hc h.1).mpr (by omega)⟩

/-- Sufficient size for the unconditional sharp bound and rigidity. -/
def n₀ : ℕ := 6592

theorem competitive_exact {P : Finset Point} (hn : n₀ ≤ P.card)
    (ht : orchardNumber P.card ≤ N P 3) :
    CosetModel P ∧ N P 3 = orchardNumber P.card := by
  have h : Competitive P := ⟨(show 3 ≤ n₀ by decide).trans hn,ht⟩
  by_cases hu : 8091 ≤ P.card
  · exact h.exact (h.cover (by omega)) (k := 29) (by decide) hu
  have hc := extremal_near cubic_law (refined_concentration h hn (by omega))
    ((by decide : 26*(245+1)+96 ≤ n₀).trans hn) ht
  have he := floor_lower h.1 ht
  have hh := general_bound P
  have := h.1
  exact ⟨hc,(coset_equality hc h.1).mpr (by omega)⟩

theorem orchard : OrchardFrom n₀ := by
  intro P hn
  rcases le_total (N P 3) (orchardNumber P.card) with ht|ht
  · exact ht
  exact (competitive_exact hn ht).2.le

/-- Theorem 1.3 in the notation of the paper. No general-position assumption. -/
theorem theorem_1_3 (P : Finset (ℝ × ℝ)) (hn : 6592 ≤ P.card) :
    N P 3 ≤ ⌊(P.card : ℝ) * (P.card - 3) / 6⌋₊ + 1 := by
  rw [← floor_real _ ((show 3 ≤ 6592 by decide).trans hn)]
  exact orchard P hn

theorem orchard_real (P : Finset Point) (hn : 6592 ≤ P.card) :
    N P 3 ≤ ⌊(P.card : ℝ) * (P.card - 3) / 6⌋₊ + 1 :=
  theorem_1_3 P hn

/-- The upper bound is attained at every size above the threshold. -/
theorem orchard_max (n : ℕ) (hn : 6592 ≤ n) :
    IsGreatest {t | ∃ P : Finset Point, P.card = n ∧ N P 3 = t} (orchardNumber n) := by
  constructor
  · obtain ⟨P,hp,ht,_⟩ := attain n ((show 3 ≤ 6592 by decide).trans hn)
    exact ⟨P,hp,ht⟩
  · rintro t ⟨P,hp,rfl⟩
    subst n
    exact orchard P hn

theorem orchard_exact (n : ℕ) (hn : 6592 ≤ n) :
    IsGreatest {t | ∃ P : Finset (ℝ × ℝ), P.card = n ∧ N P 3 = t}
      (⌊(n : ℝ) * (n - 3) / 6⌋₊ + 1) := by
  rw [← floor_real _ ((show 3 ≤ 6592 by decide).trans hn)]
  exact orchard_max n hn

variable {P : Finset Point}

theorem extremal_coset (hn : 6592 ≤ P.card)
    (ht : orchardNumber P.card ≤ N P 3) : CosetModel P :=
  (competitive_exact hn ht).1

theorem extremal_iff (hn : 6592 ≤ P.card) :
    N P 3 = orchardNumber P.card ↔ CosetModel P ∧ N P 2 < P.card := by
  have h := (show 3 ≤ 6592 by decide).trans hn
  constructor
  · intro ht
    have hc := extremal_coset hn ht.ge
    exact ⟨hc,(coset_equality hc h).mp ht⟩
  exact fun ⟨hc,he⟩ => (coset_equality hc h).mpr he

end Orchard
