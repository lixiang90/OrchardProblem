module

public import Orchard.OuterBound
public import Research.Cover1776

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
  have hm : 10*(9*k+11+1)+51 ≤ P.card := by
    nlinarith only [hk,hn,Nat.mul_le_mul_left k hk]
  have hc := extremal_near cubic_law (concentrated h hs hk hn) hm h.2
  have he := floor_lower h.1 h.2
  have hh := general_bound P
  have := h.1
  exact ⟨hc,(coset_equality hc h.1).mpr (by omega)⟩

/-- Sufficient size for the sharp bound, without an equality classification. -/
def n₀ : ℕ := 762

/-- The separate proof of the equality classification has a larger cutoff. -/
def rigidityThreshold : ℕ := 1776

theorem competitive_exact {P : Finset Point} (hn : rigidityThreshold ≤ P.card)
    (ht : orchardNumber P.card ≤ N P 3) :
    CosetModel P ∧ N P 3 = orchardNumber P.card :=
  Cover1776.competitive_exact hn ht

theorem orchard : OrchardFrom n₀ := Outer.upper

/-- Theorem 1.3 in the notation of the paper. No general-position assumption. -/
theorem theorem_1_3 (P : Finset (ℝ × ℝ)) (hn : 762 ≤ P.card) :
    N P 3 ≤ ⌊(P.card : ℝ) * (P.card - 3) / 6⌋₊ + 1 := by
  rw [← floor_real _ ((show 3 ≤ 762 by decide).trans hn)]
  exact orchard P hn

theorem orchard_real (P : Finset Point) (hn : 762 ≤ P.card) :
    N P 3 ≤ ⌊(P.card : ℝ) * (P.card - 3) / 6⌋₊ + 1 :=
  theorem_1_3 P hn

/-- The upper bound is attained at every size above the threshold. -/
theorem orchard_max (n : ℕ) (hn : 762 ≤ n) :
    IsGreatest {t | ∃ P : Finset Point, P.card = n ∧ N P 3 = t} (orchardNumber n) := by
  constructor
  · obtain ⟨P,hp,ht,_⟩ := attain n (by omega)
    exact ⟨P,hp,ht⟩
  · rintro _ ⟨P,hp,rfl⟩
    subst n
    exact orchard P hn

theorem orchard_exact (n : ℕ) (hn : 762 ≤ n) :
    IsGreatest {t | ∃ P : Finset (ℝ × ℝ), P.card = n ∧ N P 3 = t}
      (⌊(n : ℝ) * (n - 3) / 6⌋₊ + 1) := by
  rw [← floor_real _ ((show 3 ≤ 762 by decide).trans hn)]
  exact orchard_max n hn

/-- Exact maxima at the two boundary sizes and the former gap. -/
theorem orchard_762 :
    IsGreatest {t | ∃ P : Finset Point, P.card = 762 ∧ N P 3 = t} 96394 :=
  orchard_max 762 (by decide)

theorem orchard_763 :
    IsGreatest {t | ∃ P : Finset Point, P.card = 763 ∧ N P 3 = t} 96647 :=
  orchard_max 763 (by decide)

theorem orchard_793 :
    IsGreatest {t | ∃ P : Finset Point, P.card = 793 ∧ N P 3 = t} 104412 :=
  orchard_max 793 (by decide)

/-- The stronger defect budget at 792 also gives the sharp maximum there. -/
theorem orchard_792 :
    IsGreatest {t | ∃ P : Finset Point, P.card = 792 ∧ N P 3 = t} 104149 := by
  rw [show 104149 = orchardNumber 792 by decide]
  constructor
  · obtain ⟨P,hp,ht,_⟩ := attain 792 (by decide)
    exact ⟨P,hp,ht⟩
  · rintro _ ⟨P,hp,rfl⟩
    simpa only [hp] using Edge.at792 P hp

variable {P : Finset Point}

theorem extremal_coset (hn : 1776 ≤ P.card)
    (ht : orchardNumber P.card ≤ N P 3) : CosetModel P :=
  (competitive_exact hn ht).1

theorem extremal_iff (hn : 1776 ≤ P.card) :
    N P 3 = orchardNumber P.card ↔ CosetModel P ∧ N P 2 < P.card := by
  have h := (show 3 ≤ 1776 by decide).trans hn
  constructor
  · intro ht
    have hc := extremal_coset hn ht.ge
    exact ⟨hc,(coset_equality hc h).mp ht⟩
  exact fun ⟨hc,he⟩ => (coset_equality hc h).mpr he

end Orchard
