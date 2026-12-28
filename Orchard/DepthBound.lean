module

public import Orchard.DepthBill
public import Orchard.Port875

/-!
# The real orchard maximum from 828

Below 875 a line with at least 38 originals lowers the average price to
at most 72. With the resulting line bound we may use the 101-point cubic
cap and the two-distance estimate on one and the same system of strips.
-/
@[expose] public section
noncomputable section
open Finset
open KyOrchard KyOrchard.RealRows
open KyOrchardLosses (total)
open KyOrchardTail (Pivot)

namespace Orchard.Depth

variable {S : Finset KyOrchard.Point}

theorem line_bound (c : ArrangementRuns S) (hv : Violates S) (hn : 827 ≤ S.card)
    (hu : S.card < 875) (hb : total c.system.pivots Pivot.charge + 648 +
      22*(richCost S : ℤ) ≤ 90*((S.card : ℤ) - (highPoints S).card)) :
    maxLine S ≤ 37 := by
  by_contra! h
  have hrich := rich_line_cost S (by omega)
  have hs : (38 : ℤ)*37 ≤ (maxLine S : ℤ)*((maxLine S : ℤ)-1) :=
    mul_le_mul (by omega) (by omega) (by decide) (by omega)
  have hx : 703 ≤ (richCost S : ℤ) := by linarith only [hrich,hs]
  have hbudget : total c.system.pivots Pivot.charge ≤
      72*((S.card : ℤ) - (highPoints S).card) := by omega
  obtain ⟨p,hp,he,hprice,hmin⟩ := c.system.min_clean hv hbudget
  exact c.system.whole_step (m := 0) (t := 9) hv c.paths (by decide) (by omega)
    (by omega) (by decide) hp he (c.system.charge_nonneg p) (by omega) hprice hmin hbudget

open KyOrchard.Dual in
/-- Keep the four-point lines in the rim estimate until the final comparison.
This also records the price of a four-point line meeting other high lines. -/
theorem rim (hv : Violates S) (hn : 12 ≤ S.card) :
    ∃ c : ArrangementRuns S, c.Witnessed ∧ total c.system.pivots Pivot.charge +
      288 + 360 * (N S 4 : ℤ) + 67 * (richCost S : ℤ) ≤ 90 * (defects S : ℤ) := by
  have hs := hv.spans (by omega)
  have hl := six_slack hv hn
  obtain ⟨c,hw,hc⟩ := regular_credit hs hl
  refine ⟨c,hw,?_⟩
  have := rim_joint hs (by omega)
  have := free_multiple hs
  have := high_excess S
  have := mass_split S
  have := mass_le S
  have := wide_bound hs
  rw [← Port875.count_eq]
  unfold defects at *
  omega

/-- D counts defective pairs, H counts originals on high lines and J is the
total strip charge. The two inequalities refer to the same system. -/
theorem bounds (hn : 827 ≤ S.card) (hu : S.card < 875)
    (ht : orchardNumber S.card < N S 3) :
    let H := ((highPoints S).card : ℤ)
    let D := (defects S : ℤ)
    ∃ J : ℤ, 0 ≤ J ∧ D ≤ (S.card:ℤ)-4 ∧ (S.card = 828 → D ≤ 822) ∧
      J+288+90*H+22*(richCost S : ℤ) ≤ 90*D ∧
      J+288+360*(N S 4 : ℤ)+67*(richCost S : ℤ) ≤ 90*D ∧
      224*((S.card:ℤ)-H)*((S.card:ℤ)-1)+3792*D ≤ 2120*J := by
  have hv : Violates S := by
    unfold Violates
    rwa [Port875.triples_eq,Port875.formula_eq (by omega)]
  obtain ⟨c,hw,hc⟩ := rim hv (by omega)
  have hh := highPoints_bound S
  rw [Port875.count_eq] at hh
  have hd : (defects S : ℤ) ≤ (S.card : ℤ) - 4 := by
    have h := hv.budget
    split at h <;> omega
  have hs : S.card = 828 → (defects S : ℤ) ≤ 822 := by
    intro h
    have hb := hv.budget
    rw [h] at hb
    norm_num at hb
    exact_mod_cast hb
  have hl := line_bound c hv hn hu (by omega)
  have hr := reverse c (hv.spans (by omega)) (by omega) hw hl
    (fun _ hf hg => c.smooth101 hv (by omega) hl (by omega) hf hg)
  refine ⟨total c.system.pivots Pivot.charge,?_,hd,hs,by omega,hc,hr⟩
  rw [System.total_charge]
  exact sum_nonneg fun p _ => c.system.charge_nonneg p

theorem margin {n H D J : ℤ} (hn : 829 ≤ n) (hj : 0 ≤ J)
    (hd : D ≤ n-4) (hb : J+288+90*H ≤ 90*D) :
    2120*J + 85248 + 5328*H + 256*(n-829) ≤ 224*(n-H)*(n-1)+3792*D := by
  have h : 8 ≤ n-H := by omega
  have step := mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr h)
  linarith only [hd,hb,step]

theorem upper (S : Finset Orchard.Point) (hn : 828 ≤ S.card) :
    N S 3 ≤ orchardNumber S.card := by
  rcases lt_or_ge S.card 875 with hu|hu
  · by_contra! ht
    obtain ⟨J,hJ,hD,hs,hb,_,hr⟩ := bounds (by omega) hu ht
    by_cases h : S.card = 828
    · have he := hs h
      rw [h] at hr
      norm_num at hr
      omega
    have := margin (H := ((highPoints S).card:ℤ)) (show 829 ≤ (S.card:ℤ) by omega)
      hJ hD (by omega)
    omega
  exact Port875.upper S hu

/-- The deficit below 828 is small enough to leave only thirteen candidate
multiplicity vectors for a strict counterexample on 827 points. -/
theorem at827 (S : Finset Orchard.Point) (hn : S.card = 827) :
    N S 3 ≤ 113575 ∨
      (N S 3 = 113576 ∧ N S 2 + 6 * N S 4 = 823 ∧ N S 4 ≤ 12 ∧
       ∀ k, 5 ≤ k → N S k = 0) := by
  by_cases ht : N S 3 ≤ 113575
  · exact .inl ht
  right
  have he : orchardNumber S.card = 113575 := by rw [hn]; decide
  obtain ⟨J,_,hd,_,hb,hb',hr⟩ := bounds (S := S) (by omega) (by omega) (by omega)
  have hp := pair_equation S
  rw [Port875.triples_eq,hn] at hp
  rw [hn] at hd hr
  norm_num at hp hd hr
  have hx : richCost S ≤ 6 := by omega
  have hl : maxLine S ≤ 4 := by
    by_contra! hc
    have := rich_line_cost S hc
    have hh : (5:ℤ)*4 ≤ (maxLine S:ℤ)*((maxLine S:ℤ)-1) :=
      mul_le_mul (by omega) (by omega) (by decide) (by omega)
    omega
  have hz : richCost S = 0 := by
    have hf : (lines S).filter (fun l => 5 ≤ (pointsOn S l).card) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro l h
      have := line_le_max (by omega : 2 ≤ S.card) (mem_lines.mp h).1
      omega
    rw [richCost,hf,sum_empty]
  have hh := highPoints_bound S
  rw [Port875.count_eq] at hh
  have hd' : defects S = N S 2 + 6 * N S 4 := by
    rw [defects,ordinaryLines,hz,Port875.count_eq,Port875.count_eq,add_zero]
  refine ⟨by omega,by omega,by omega,?_⟩
  intro k hk
  rw [← Port875.count_eq,card_eq_zero]
  exact eq_empty_of_forall_notMem fun l h => by
    obtain ⟨hi,hs⟩ := (mem_linesOfSize (by omega : 2 ≤ k)).mp h
    have := line_le_max (by omega : 2 ≤ S.card) hi
    omega

/-- The scalar estimates alone do not rule out 827. This is an arithmetic
witness only. It does not assert that points or strips exist. -/
theorem relaxed827 :
    orchardNumber 827 = 113575 ∧
    Nat.choose 827 2 = 3*113576 + 823 ∧
    (73782 : ℤ) = 8*9017 + 2*823 ∧
    (73782 : ℤ)+288 = 90*823 ∧
    (224 : ℤ)*827*826 + 3792*823 + 282176 = 2120*73782 := by
  decide +kernel

end Orchard.Depth
