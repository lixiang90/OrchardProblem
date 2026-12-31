module

public import Orchard.OuterBill
public import Orchard.OuterPopulation

/-!
# Sharp orchard bound from 762

The two prices are 1812 and 1921. Only pivots from a single support
can use the second one, and each such pivot needs it at most once.
-/
@[expose] public section
noncomputable section
open Finset
open KyOrchard KyOrchard.RealRows
open KyOrchardLosses (total)
open KyOrchardTail (Pivot)

namespace Orchard.Outer

variable {S : Finset KyOrchard.Point}

theorem joint (hn : 759 ≤ S.card) (hu : S.card < 794)
    (ht : orchardNumber S.card < N S 3) :
    let H := ((highPoints S).card : ℤ)
    let D := (defects S : ℤ)
    ∃ J : ℤ, 0 ≤ J ∧ D ≤ (S.card:ℤ)-4 ∧ (S.card = 762 → D ≤ 756) ∧
      J+288+90*H ≤ 90*D ∧
      J+288+360*(N S 4:ℤ)+67*(richCost S:ℤ) ≤ 90*D ∧
      (208*(S.card:ℤ)-192*H)*((S.card:ℤ)-1)+3208*D ≤ 1812*J + 88072 := by
  have hv : Violates S := by
    unfold Violates
    rwa [Port875.triples_eq,Port875.formula_eq (by omega)]
  obtain ⟨c,hw,hc⟩ := Depth.rim hv (by omega)
  have hh := highPoints_bound S
  rw [Port875.count_eq] at hh
  have hd : (defects S : ℤ) ≤ (S.card : ℤ) - 4 := by
    have h := hv.budget
    split at h <;> omega
  have hs : S.card = 762 → (defects S : ℤ) ≤ 756 := by
    intro h
    have hb := hv.budget
    rw [h] at hb
    norm_num at hb
    exact_mod_cast hb
  have hl := Edge.coarse_line (S := S) (by omega)
  have hb : total c.system.pivots Pivot.charge + 648 ≤
      90*((S.card:ℤ) - (highPoints S).card) := by omega
  have hi := initial c hv hn hl hb
  have cap := fun F => population101 (F := F) c hw hn hl hb hi
  have hl' := line_bound c hv hn hu hl hi (by omega)
  obtain ⟨U,hsu,hcard,hsub⟩ := common c hn hu hl hb cap
  have hr := reverse c (hv.spans (by omega)) (by omega) hu hw hl' cap hsu hcard hsub
  refine ⟨total c.system.pivots Pivot.charge,?_,hd,hs,by omega,hc,hr⟩
  rw [System.total_charge]
  exact sum_nonneg fun p _ => c.system.charge_nonneg p

/-- Relaxing the stronger high-point estimate suffices at and above 762. -/
theorem bounds (hn : 762 ≤ S.card) (hu : S.card < 794)
    (ht : orchardNumber S.card < N S 3) :
    let H := ((highPoints S).card : ℤ)
    let D := (defects S : ℤ)
    ∃ J : ℤ, 0 ≤ J ∧ D ≤ (S.card:ℤ)-4 ∧ (S.card = 762 → D ≤ 756) ∧
      J+288+90*H ≤ 90*D ∧
      208*((S.card:ℤ)-H)*((S.card:ℤ)-1)+3208*D ≤ 1812*J + 88072 := by
  obtain ⟨J,hJ,hD,hs,hb,_,hr⟩ := joint (by omega) hu ht
  refine ⟨J,hJ,hD,hs,hb,?_⟩
  have hpos := mul_nonneg (show (0:ℤ) ≤ (highPoints S).card by omega)
    (show (0:ℤ) ≤ (S.card:ℤ)-1 by omega)
  linarith only [hpos,hr]

/-- The new estimates also bound the remaining multiplicity vectors
at the next three sizes. They do not assert their realizability. -/
theorem frontier (S : Finset Orchard.Point) (hn : 759 ≤ S.card) (hu : S.card ≤ 761)
    (ht : orchardNumber S.card < N S 3) :
    N S 3 = orchardNumber S.card + 1 ∧
      N S 2 + 6*N S 4 = S.card - (if S.card = 759 then 6 else 4) ∧
      N S 4 ≤ (if S.card = 760 then 6 else 4) ∧
      ∀ k, 5 ≤ k → N S k = 0 := by
  obtain ⟨J,_,_,_,_,hc,hr⟩ := joint hn (by omega) ht
  have hh := highPoints_bound S
  rw [Port875.count_eq] at hh
  have hp := pair_equation S
  rw [Port875.triples_eq] at hp
  have hsmall : richCost S ≤ 9 ∧ N S 3 = orchardNumber S.card + 1 ∧
      N S 4 ≤ (if S.card = 760 then 6 else 4) ∧
      defects S = S.card - (if S.card = 759 then 6 else 4) := by
    rcases show S.card = 759 ∨ S.card = 760 ∨ S.card = 761 by omega with e|e|e <;>
      rw [e] at hp hr ht ⊢ <;> norm_num [orchardNumber] at hp hr ht ⊢ <;> omega
  have hl : maxLine S ≤ 4 := by
    by_contra! h
    have := rich_line_cost S h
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
  have hd : defects S = N S 2 + 6 * N S 4 := by
    rw [defects,ordinaryLines,hz,Port875.count_eq,Port875.count_eq,add_zero]
  refine ⟨hsmall.2.1,hd.symm.trans hsmall.2.2.2,hsmall.2.2.1,?_⟩
  intro k hk
  rw [← Port875.count_eq,card_eq_zero]
  exact eq_empty_of_forall_notMem fun l h => by
    obtain ⟨hi,hs⟩ := (mem_linesOfSize (by omega : 2 ≤ k)).mp h
    have := line_le_max (by omega : 2 ≤ S.card) hi
    omega

/-- Two binding entries of the small-support table already obstruct
uniform rescaling, even with zero surcharge and no high lines. -/
theorem scaling (K z C : ℤ) (hK : 0 ≤ K)
    (h₂₄ : 48*(K+13*z) ≤ C + 60*z)
    (h₄₅ : 90*(K+13*z) + 1604*z ≤ C + 1170*z + 52*41*z) :
    906*K ≤ 13*C ∧
    8*K*759*758 + 2*(C-8*K)*753 ≤ C*67482 ∧
    8*K*760*759 + 2*(C-8*K)*756 ≤ C*67752 ∧
    8*K*761*760 + 2*(C-8*K)*757 ≤ C*67842 := by
  constructor
  · linarith
  have : 906*K ≤ 13*C := by linarith
  constructor
  · linarith
  constructor <;> linarith

theorem margin {n H D J : ℤ} (hn : 763 ≤ n) (hj : 0 ≤ J)
    (hd : D ≤ n-4) (hb : J+288+90*H ≤ 90*D) :
    1812*J + 111456 + 4584*H + 288*(n-763) ≤ 208*(n-H)*(n-1)+3208*D := by
  have h : 8 ≤ n-H := by omega
  have step := mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr h)
  linarith only [hd,hb,step]

/-- At 762 the defect budget saves two more defective pairs. -/
theorem at762 (S : Finset Orchard.Point) (hn : S.card = 762) :
    N S 3 ≤ orchardNumber S.card := by
  by_contra! ht
  obtain ⟨_,_,_,hs,hb,hr⟩ := bounds (by omega) (by omega) ht
  have := hs hn
  rw [hn] at hr
  norm_num at hr
  omega

theorem upper (S : Finset Orchard.Point) (hn : 762 ≤ S.card) :
    N S 3 ≤ orchardNumber S.card := by
  rcases lt_or_ge S.card 794 with hu|hu
  · rcases hn.eq_or_lt with he|he
    · exact at762 S he.symm
    by_contra! ht
    obtain ⟨J,hJ,hD,_,hb,hr⟩ := bounds hn hu ht
    have := margin (show 763 ≤ (S.card:ℤ) by omega) hJ hD hb
    omega
  exact Edge.upper S hu

end Orchard.Outer
