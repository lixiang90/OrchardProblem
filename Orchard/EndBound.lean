module

public import Orchard.EndBill
public import Orchard.EndPopulation

/-!
# The exact real orchard maximum from 794

First use the 103-point population bound to obtain a minimum clean
charge of 72 from 793, and 71 at 792. This excludes a line of 37 originals. On the same runs
the parity cut, cycle bounds and endpoint scores now apply together.
-/
@[expose] public section
noncomputable section
open Finset
open KyOrchard KyOrchard.RealRows
open KyOrchardLosses (total)
open KyOrchardTail (Pivot)

namespace Orchard.Edge

variable {S : Finset KyOrchard.Point}

lemma coarse_line (hd : defects S ≤ 823) : maxLine S ≤ 41 := by
  by_contra! h
  have := rich_line_cost S (by omega)
  have hs : (42:ℤ)*41 ≤ (maxLine S:ℤ)*((maxLine S:ℤ)-1) :=
    mul_le_mul (by omega) (by omega) (by decide) (by omega)
  unfold defects at hd
  omega

theorem line_bound (c : ArrangementRuns S) (hu : S.card < 828)
    (hmin : ∀ p ∈ S, p ∉ highPoints S → (if S.card = 792 then (71:ℤ) else 72) ≤ (c.system.pivot p).charge)
    (hb : total c.system.pivots Pivot.charge + 648 + 22*(richCost S:ℤ) ≤
      90*((S.card:ℤ) - (highPoints S).card)) : maxLine S ≤ 36 := by
  by_contra! h
  have := rich_line_cost S (by omega)
  have hs : (37:ℤ)*36 ≤ (maxLine S:ℤ)*((maxLine S:ℤ)-1) :=
    mul_le_mul (by omega) (by omega) (by decide) (by omega)
  have ht : (∑ _p ∈ S \ highPoints S, (if S.card = 792 then (71:ℤ) else 72)) ≤
      ∑ p ∈ S \ highPoints S, (c.system.pivot p).charge := by
    apply sum_le_sum
    intro p hp
    exact hmin p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
  have hl := ht.trans (c.system.subset_charge sdiff_subset)
  rw [sum_const,nsmul_eq_mul,clean_count] at hl
  split at hl <;> omega

theorem bounds (hn : 792 ≤ S.card) (hu : S.card < 828)
    (ht : orchardNumber S.card < N S 3) :
    let H := ((highPoints S).card : ℤ)
    let D := (defects S : ℤ)
    ∃ J : ℤ, 0 ≤ J ∧ D ≤ (S.card:ℤ)-4 ∧ (S.card = 792 → D ≤ 786) ∧
      J+288+90*H+22*(richCost S : ℤ) ≤ 90*D ∧
      J+288+360*(N S 4 : ℤ)+67*(richCost S : ℤ) ≤ 90*D ∧
      16*((S.card:ℤ)-H)*((S.card:ℤ)-1)+258*D ≤ 145*J := by
  have hv : Violates S := by
    unfold Violates
    rwa [Port875.triples_eq,Port875.formula_eq (by omega)]
  obtain ⟨c,hw,hc⟩ := Depth.rim hv (by omega)
  have hh := highPoints_bound S
  rw [Port875.count_eq] at hh
  have hd : (defects S : ℤ) ≤ (S.card : ℤ) - 4 := by
    have h := hv.budget
    split at h <;> omega
  have hs : S.card = 792 → (defects S : ℤ) ≤ 786 := by
    intro h
    have hb := hv.budget
    rw [h] at hb
    norm_num at hb
    exact_mod_cast hb
  have hl := coarse_line (S := S) (by omega)
  have hb : total c.system.pivots Pivot.charge + 648 ≤
      90*((S.card:ℤ) - (highPoints S).card) := by omega
  obtain ⟨hmin,hcap⟩ := bootstrap c hw hv hn hl hb
  have hl' := line_bound c hu hmin (by omega)
  have hr := reverse c (hv.spans (by omega)) (by omega) hw hl' (by
    intro F hf hg
    have := population101 c hw hn hl hb hf hg (hcap F hf hg)
    have := smooth_add_singular S F
    omega)
  refine ⟨total c.system.pivots Pivot.charge,?_,hd,hs,by omega,hc,by linarith only [hr]⟩
  rw [System.total_charge]
  exact sum_nonneg fun p _ => c.system.charge_nonneg p

theorem margin {n H D J : ℤ} (hn : 794 ≤ n) (hj : 0 ≤ J)
    (hd : D ≤ n-4) (hb : J+288+90*H ≤ 90*D) :
    145*J + 10352 + 362*H + 24*(n-794) ≤ 16*(n-H)*(n-1)+258*D := by
  have h : 8 ≤ n-H := by omega
  have step := mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr h)
  linarith only [hd,hb,step]

theorem upper (S : Finset Orchard.Point) (hn : 794 ≤ S.card) :
    N S 3 ≤ orchardNumber S.card := by
  rcases lt_or_ge S.card 828 with hu|hu
  · by_contra! ht
    obtain ⟨J,hJ,hD,_,hb,_,hr⟩ := bounds (by omega) hu ht
    have := margin (H := ((highPoints S).card:ℤ)) (show 794 ≤ (S.card:ℤ) by omega)
      hJ hD (by omega)
    omega
  exact Depth.upper S hu

/-- The stronger defect budget also settles the size two below the cutoff. -/
theorem at792 (S : Finset Orchard.Point) (hn : S.card = 792) :
    N S 3 ≤ orchardNumber S.card := by
  by_contra! ht
  obtain ⟨_,_,_,hs,hb,_,hr⟩ := bounds (by omega) (by omega) ht
  have := hs hn
  rw [hn] at hr
  norm_num at hr
  omega

/-- The deficit below 794 is small enough to leave only two candidate
multiplicity vectors for a strict counterexample on 793 points. -/
theorem at793 (S : Finset Orchard.Point) (hn : S.card = 793) :
    N S 3 ≤ 104412 ∨
      (N S 3 = 104413 ∧ N S 2 + 6 * N S 4 = 789 ∧ N S 4 ≤ 1 ∧
       ∀ k, 5 ≤ k → N S k = 0) := by
  by_cases ht : N S 3 ≤ 104412
  · exact .inl ht
  right
  have he : orchardNumber S.card = 104412 := by rw [hn]; decide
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

/-- At the boundary, there is at most one four-point line. -/
theorem overlap793 (S : Finset Orchard.Point) (hn : S.card = 793) (h : 104412 < N S 3) :
    let t := N S 4
    let H := (highPoints S).card
    H = 4*t := by
  have hf : orchardNumber S.card = 104412 := by rw [hn]; decide
  obtain ⟨_,_,_,_,_,hc,hr⟩ := bounds (S := S) (by omega) (by omega) (by omega)
  have hh := highPoints_bound S
  rw [Orchard.Port875.count_eq] at hh
  have he := KyOrchard.pair_equation S
  rw [hn,Port875.triples_eq] at he
  rw [hn] at hr
  norm_num at hr he
  have ht := (at793 S hn).resolve_left (by omega)
  have hx : KyOrchard.richCost S = 0 := by
    unfold KyOrchard.defects KyOrchard.ordinaryLines at he
    rw [Port875.count_eq,Port875.count_eq] at he
    omega
  dsimp only
  omega

/-- The short case at length 29 and the long case at length 46 force
a normalized allowance of at least 145/2 under uniform rescaling. -/
theorem scaling (K z C : ℤ) (hK : 0 ≤ K)
    (h₂₉ : 58*(K+2*z) ≤ C + 58*z)
    (h₄₆ : 92*(K+2*z) + 242*z ≤ C + 184*z + 8*40*z) :
    145*K ≤ 2*C ∧ 8*K*793*792 + 2*(C-8*K)*789 ≤ C*70722 := by
  constructor <;> linarith

/-- This arithmetic witness meets the relaxed inequalities. It has no
assertion of geometric realizability. -/
theorem relaxed793 :
    orchardNumber 793 = 104412 ∧
    Nat.choose 793 2 = 3*104413 + 789 ∧
    (70722 : ℤ) = 8*8643 + 2*789 ∧
    (70722 : ℤ)+288 = 90*789 ∧
    (16 : ℤ)*793*792 + 258*789 + 2232 = 145*70722 := by
  decide +kernel

end Orchard.Edge
