import Orchard.EndBound

/-!
# The first unresolved size

Retain one unit per partner at a high pivot and the cost of every
nonmandatory hole. At 793 the four-point alternative then drops out.
This file can be checked independently after building Orchard.EndBound.
-/
noncomputable section
open Finset
open scoped Classical
open KyOrchard KyOrchard.RealRows
open KyOrchard.Dual (Spans)
open KyOrchardPlane (Form)
open KyOrchardLosses (total)
open KyOrchardTail (Pivot)
open Orchard Orchard.Edge

namespace Orchard.Boundary793

variable {S : Finset KyOrchard.Point} {p : KyOrchard.Point} {d : Run}

def fee (S : Finset KyOrchard.Point) (p q : KyOrchard.Point) :=
  8*Edge.weight S p q + if p ∈ highPoints S then 1 else 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma short : ∀ m : Fin 37, 66*m.val ≤ 2320 + 16*outgoing m := by
  decide +kernel

lemma high (hn : S.card = 793) (h : d.Valid S p) (ht : d.Traced S p)
    (he : p ∈ highPoints S) : ∑ x ∈ d.partners, fee S p x ≤ 2320 := by
  have le (x : KyOrchard.Point) (_ : x ∈ d.partners) :
      fee S p x + 16*value S p x ≤ 33 := by
    simp only [fee,Edge.weight,ite_eq_left he]
    have := transfer_bounds S x p
    have := transfer_bounds S p x
    omega
  have hb := sum_le_sum le
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,h.card] at hb
  by_cases hm : d.m < 37
  · have test : 66*d.m ≤ 2320 + 16*outgoing d.m := short ⟨d.m,hm⟩
    have := score_sum h ht
    omega
  have hl : d.partners.card ≤ S.card :=
    card_le_card (h.path.subset.trans (erase_subset _ _))
  rw [h.card] at hl
  have hs := h.trimmed (value S p) (t := 0) (r := 2) (by omega) (by
    intro i hi
    have hi' := mem_Ico.mp hi
    have hu : 2 ≤ score i (d.m-1-i) := (full_score (by omega)).ge
    exact ⟨hu.trans (column_score h ht (by omega)),
      hu.trans (column_score h.flip ht.flip (by change i < d.m; omega))⟩)
  omega

variable (c : ArrangementRuns S)

/-- A hole costs at most 65 units, with 33 units saved on a defective
pair. A covered point can be charged to any strip containing it. -/
lemma budget (hn : S.card = 793) (hs : Spans S) (hw : c.Witnessed)
    (hl : maxLine S ≤ 36)
    (hb : ∀ F : Form ℝ, F.full → F.noLine → (smoothSet S F).card ≤ 101)
    (hp : p ∈ S) :
    8 * (∑ x ∈ S.erase p, (Edge.weight S p x : ℤ)) + 33*(defectDegree S p:ℤ) +
      225*(c.system.pivot p).holes + (if p ∈ highPoints S then 792 else 0) ≤
      290 * (c.system.pivot p).charge := by
  have hd (d : Run) (h : d ∈ c.runs p) : ∑ x ∈ d.partners, fee S p x ≤ 2320 := by
    obtain ⟨ho,ht⟩ := hw p hp d h
    have hv := c.valid p hp d h
    by_cases he : p ∈ highPoints S
    · exact high hn hv ht he
    have hclean := clean_bound hv ht ho hs (by omega) he hl hb
    simp only [fee,ite_eq_right he,add_zero,← mul_sum]
    omega
  have hc : (∑ x ∈ c.system.covered p, fee S p x) ≤ (c.runs p).length*2320 :=
    run_sum_bound _ _ _ hd
  have hh (x : KyOrchard.Point) (_ : x ∈ c.system.holes p) :
      fee S p x + (if x ∈ defectNeighbors S p then 33 else 0) ≤ 65 := by
    have := transfer_bounds S x p
    unfold fee Edge.weight
    by_cases hx : x ∈ defectNeighbors S p
    · rw [ite_eq_left hx,transfer_zero (defectPairs_symm ((mem_defectNeighbors hp).mp hx))]
      split_ifs <;> omega
    rw [ite_eq_right hx]
    split_ifs <;> omega
  have h₁ := sum_le_sum hh
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (c.mandatory hp),
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,← defectDegree] at h₁
  have sub : c.system.covered p ⊆ S.erase p := by
    intro x hx
    obtain ⟨T,ht,hx⟩ := System.exists_strip hx
    exact c.system.partners p hp T ht hx
  have eq : (∑ x ∈ c.system.holes p, fee S p x) + (∑ x ∈ c.system.covered p, fee S p x) =
      ∑ x ∈ S.erase p, fee S p x := sum_sdiff sub
  have h₂ : (∑ x ∈ S.erase p, fee S p x) + 33 * defectDegree S p +
      225 * (c.system.holes p).card ≤ 290 * (8*(c.runs p).length + (c.system.holes p).card) := by
    omega
  simp only [fee,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_erase_of_mem hp,hn] at h₂
  rw [Pivot.charge,System.holes_card,System.count]
  simp only [ArrangementRuns.system,List.length_map] at *
  split_ifs at h₂ ⊢ <;> norm_cast
  omega

lemma ledger (hn : S.card = 793) (hs : Spans S) (hw : c.Witnessed)
    (hl : maxLine S ≤ 36)
    (hb : ∀ F : Form ℝ, F.full → F.noLine → (smoothSet S F).card ≤ 101) :
    let b := ∑ p ∈ S, (c.system.pivot p).count
    let m := ∑ p ∈ S, (c.system.pivot p).holes
    0 ≤ b ∧ 2*(defects S:ℤ) ≤ m ∧
      total c.system.pivots Pivot.charge = 8*b+m ∧
      32*(793-((highPoints S).card:ℤ))*792 + 66*(defects S:ℤ) +
        225*m + 792*((highPoints S).card:ℤ) ≤ 290 * total c.system.pivots Pivot.charge := by
  let f (p q : KyOrchard.Point) : ℤ := Edge.weight S p q
  let w (p q : KyOrchard.Point) : ℤ := Edge.transfer S p q
  have h := ordered_cost S f w 4 (by
    intro p hp x hx
    unfold f w Edge.weight
    split_ifs <;> omega)
  rw [hn] at h
  norm_num at h
  have hfee := sum_le_sum (s := S) fun _ hp => budget c hn hs hw hl hb hp
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,
    ← Nat.cast_sum,sum_defectDegree,← System.total_charge,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr (highPoints_subset S),sum_const,nsmul_eq_mul] at hfee
  have hd := sum_le_sum (s := S) fun _ hp => c.degree_le_holes hp
  rw [← Nat.cast_sum,sum_defectDegree] at hd
  refine ⟨sum_nonneg (fun _ _ => Pivot.count_nn _),?_,?_,?_⟩
  · push_cast at hd
    exact hd
  · rw [System.total_charge]
    simp only [Pivot.charge,sum_add_distrib,← mul_sum]
  · unfold f at h
    push_cast at hfee
    linarith only [h,hfee]

/-- A strict violation would have no high line. The fee J is the
charge of a witnessed system, b its strip count and m its hole count. -/
theorem constraints (S : Finset KyOrchard.Point) (hn : S.card = 793)
    (hx : 104412 < N S 3) :
    N S 2 = 789 ∧ N S 3 = 104413 ∧ (∀ k, 4 ≤ k → N S k = 0) ∧
    ∃ c : ArrangementRuns S, c.Witnessed ∧
      let J := total c.system.pivots Pivot.charge
      let b := ∑ p ∈ S, (c.system.pivot p).count
      let m := ∑ p ∈ S, (c.system.pivot p).holes
      J = 8*b+m ∧ 8641 ≤ b ∧ b ≤ 8643 ∧ 1578 ≤ m ∧ m ≤ 1594 ∧
      70710 ≤ J ∧ J ≤ 70722 ∧ 290*(70722-J) + 225*(m-1578) ≤ 4464 := by
  have ht : orchardNumber S.card < N S 3 := by
    rw [show orchardNumber S.card = 104412 by rw [hn]; decide]
    exact hx
  have hv : Violates S := by
    unfold Violates
    rwa [Port875.triples_eq,Port875.formula_eq (by omega)]
  obtain ⟨c,hw,hc⟩ := Depth.rim hv (by omega)
  have he := (at793 S hn).resolve_left (by omega)
  have hh := overlap793 S hn hx
  dsimp only at hh
  have hp := pair_equation S
  rw [hn,Port875.triples_eq] at hp
  norm_num at hp
  have hd : defects S = 789 := by omega
  have hl := coarse_line (S := S) (by omega)
  have hb : total c.system.pivots Pivot.charge + 648 ≤
      90*((S.card:ℤ) - (highPoints S).card) := by omega
  obtain ⟨hmin,hcap⟩ := bootstrap c hw hv (by omega) hl hb
  have hl' := line_bound c (by omega) hmin (by omega)
  have all := ledger c hn (hv.spans (by omega)) hw hl' (by
    intro F hf hg
    have := population101 c hw (by omega) hl hb hf hg (hcap F hf hg)
    have := smooth_add_singular S F
    omega)
  dsimp only at all
  obtain ⟨_,hm,hj,hs⟩ := all
  have hz : N S 4 = 0 := by omega
  refine ⟨by omega,he.1,?_,c,hw,?_⟩
  · intro k hk
    rcases eq_or_lt_of_le hk with rfl|h
    · exact hz
    exact he.2.2.2 k h
  have even : 2 ∣ total c.system.pivots Pivot.charge := by
    rw [System.total_charge]
    apply Finset.dvd_sum
    intro p hp
    have := c.system.charge_parity c.paths hp
    rw [hn] at this
    omega
  dsimp only
  omega

/-- At least four points would be joined to all the others exclusively
by lines containing exactly three originals. -/
theorem four_full (S : Finset KyOrchard.Point) (hn : S.card = 793)
    (hx : 104412 < N S 3) :
    4 ≤ (S.filter fun p => ∀ q ∈ S.erase p, (pointsOn S (line p q)).card = 3).card := by
  have ht := (constraints S hn hx).2.1
  have hp := pair_equation S
  rw [hn,Port875.triples_eq,ht] at hp
  norm_num at hp
  let A := S.filter fun p => ∀ q ∈ S.erase p, (pointsOn S (line p q)).card = 3
  have sub : A ⊆ S := filter_subset _ _
  have hh (p : KyOrchard.Point) (he : p ∈ S) :
      2 ≤ defectDegree S p + (if p ∈ A then 2 else 0) := by
    have := degree_parity he
    rw [hn] at this
    split
    · omega
    next h =>
      have hpos : 0 < defectDegree S p := by
        by_contra! hz
        apply h
        refine mem_filter.mpr ⟨he,?_⟩
        intro q hq
        obtain ⟨hne,hs⟩ := mem_erase.mp hq
        by_contra hq'
        have hm := (mem_defectNeighbors he).mpr
          (mem_defectPairs.mpr ⟨he,hs,hne.symm,hq'⟩)
        exact hz.not_gt (card_pos.mpr ⟨q,hm⟩)
      omega
  have hs := sum_le_sum hh
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    sum_defectDegree,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hs
  change 4 ≤ A.card
  omega

end Orchard.Boundary793

#check Orchard.Boundary793.constraints
#check Orchard.Boundary793.four_full
#print axioms Orchard.Boundary793.constraints
#print axioms Orchard.Boundary793.four_full
