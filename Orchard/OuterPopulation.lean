module

public import Orchard.EndBound

/-!
# A common support for all long strips in the presence of a large cubic

If a line-free cubic contains at least 102 originals, at least ten
points have charge below 82. All line-free cubics with 92 or more
originals contain them. After the parity cut, a second count localizes
all remaining supports with at least 100 originals.
-/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
open KyOrchard KyOrchard.RealRows
open KyOrchardPlane (Form)
open KyOrchardLosses (total)
open KyOrchardTail (Pivot)

namespace Orchard.Outer
open Orchard.Edge (long_support outside)

variable {S : Finset Point} {p : Point} {F : Form ℝ} (c : ArrangementRuns S)

private lemma span (hn : 759 ≤ S.card) (hl : maxLine S ≤ 41)
    {s : ℤ} (hs : 82 ≤ s) {a : ℕ} (has : 2*((a-3)/2:ℕ) ≤ s)
    (cap : ∀ B : Form ℝ, B.full → B.noLine → (zeroSet S B).card ≤ a)
    (hp : p ∈ S) (he : p ∉ highPoints S) :
    758 ≤ (c.system.pivot p).count*s + (c.system.pivot p).holes := by
  have ht := clean_span c (s := s) (by omega) hp he (by omega) (by
    intro B hb hl' k hk
    have := cap B hb hl'
    omega)
  omega

theorem initial (hv : Violates S) (hn : 759 ≤ S.card) (hl : maxLine S ≤ 41)
    (hb : total c.system.pivots Pivot.charge + 648 ≤
      90*((S.card:ℤ) - (highPoints S).card)) :
    ∀ F : Form ℝ, F.full → F.noLine → (zeroSet S F).card ≤ 104 := by
  have cap₁ (B : Form ℝ) (hB : B.full) (hL : B.noLine) : (zeroSet S B).card ≤ 119 := by
    have h := c.system.population_limit (A := 120) (m := 0) hv (by omega) hB hL
      (by decide) (by decide) (fun q _ _ => c.system.charge_nonneg q) hb (by omega) (by omega)
    omega
  have low₀ (q : Point) (hq : q ∈ S) (he : q ∉ highPoints S) :
      56 ≤ (c.system.pivot q).charge := by
    have := span c hn hl (s := 116) (by decide) (a := 119) (by decide) cap₁ hq he
    have := (c.system.pivot q).holes_nn
    unfold Pivot.charge
    omega
  have cap₀ (B : Form ℝ) (hB : B.full) (hL : B.noLine) : (zeroSet S B).card ≤ 109 := by
    have := c.system.population_limit (A := 110) hv (by omega) hB hL
      (by decide) (by decide) low₀ hb (by omega) (by omega)
    omega
  have low₁ (q : Point) (hq : q ∈ S) (he : q ∉ highPoints S) :
      64 ≤ (c.system.pivot q).charge := by
    have := span c hn hl (s := 106) (by decide) (a := 109) (by decide) cap₀ hq he
    have := (c.system.pivot q).holes_nn
    unfold Pivot.charge
    omega
  intro F hf hg
  have := c.system.population_limit (A := 105) hv (by omega) hf hg
    (by decide) (by decide) low₁ hb (by omega) (by omega)
  omega

/-- If a cubic contains at least 102 originals, then the exterior price of
91 forces ten originals of price less than 82. All of them lie on
every line-free cubic with at least 92 originals. -/
def cheap (c : ArrangementRuns S) : Finset Point :=
  S.filter fun p => (c.system.pivot p).charge < 82

lemma low (hn : 759 ≤ S.card) (hl : maxLine S ≤ 41)
    (cap : ∀ B : Form ℝ, B.full → B.noLine → (zeroSet S B).card ≤ 104)
    (hp : p ∈ S) (he : p ∉ highPoints S) : 64 ≤ (c.system.pivot p).charge := by
  have := span c hn hl (s := 100) (by decide) (a := 104) (by decide) cap hp he
  have := (c.system.pivot p).holes_nn
  unfold Pivot.charge
  omega

lemma cheap_card (hn : 759 ≤ S.card) (hl : maxLine S ≤ 41)
    (cap : ∀ B : Form ℝ, B.full → B.noLine → (zeroSet S B).card ≤ 104)
    (hb : total c.system.pivots Pivot.charge + 648 ≤
      90*((S.card:ℤ) - (highPoints S).card))
    (hf : F.full) (hg : F.noLine) (ha : 102 ≤ (zeroSet S F).card ∧ (zeroSet S F).card ≤ 104) :
    10 ≤ (cheap c).card := by
  have h (q : Point) (hq : q ∈ S) :
      (91:ℤ) ≤ (c.system.pivot q).charge + (if q ∈ cheap c then 18 else 0) +
        (if q ∈ zeroSet S F then 9 else 0) +
        (if q ∈ highPoints S then 90 else 0) := by
    by_cases hz : q ∈ zeroSet S F
    · rw [ite_eq_left hz]
      have := c.system.charge_nonneg q
      simp only [cheap,mem_filter,hq,true_and]
      by_cases he : q ∈ highPoints S
      · split_ifs <;> omega
      have := low c hn hl cap hq he
      split_ifs <;> omega
    have ho : q ∈ offSet S F := mem_offSet.mpr
      ⟨hq,fun he => hz (mem_zeroSet.mpr ⟨hq,he⟩)⟩
    have := c.system.exterior_round hf hg ho
    split_ifs <;> omega
  have hc : cheap c ⊆ S := filter_subset _ _
  have ha' : zeroSet S F ⊆ S := fun _ hx => (mem_zeroSet.mp hx).1
  have hs := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr hc,
    inter_eq_right.mpr ha',inter_eq_right.mpr (highPoints_subset S),
    sum_const,sum_const,sum_const,sum_const,← System.total_charge] at hs
  simp only [nsmul_eq_mul] at hs
  omega

lemma cheap_subset (hf : F.full) (hg : F.noLine) (ha : 92 ≤ (zeroSet S F).card) :
    cheap c ⊆ zeroSet S F := by
  intro q hq
  obtain ⟨hs,he⟩ := mem_filter.mp hq
  refine mem_zeroSet.mpr ⟨hs,?_⟩
  by_contra h
  have := c.system.exterior_round hf hg (mem_offSet.mpr ⟨hs,h⟩)
  omega

/-- Strips contained in U can overlap arbitrarily. The cost of the
extra seventeen points is paid once for their entire union. -/
lemma union_bound {U : Finset Point} (hu : U.card ≤ 103) (L : List (Finset Point))
    (h : ∀ T ∈ L, T.card ≤ 86 ∨ T ⊆ U) :
    (System.union L).card ≤ 86*L.length+17 ∧
      (U ∪ System.union L).card ≤ 86*L.length+103 := by
  induction L with
  | nil => simp [System.union,hu]
  | cons T L ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    rw [System.union,List.length_cons]
    rcases h T (List.mem_cons_self ..) with ht|ht
    · have := card_union_le T (System.union L)
      have := card_union_le T (U ∪ System.union L)
      rw [union_left_comm U]
      omega
    rw [← union_assoc,union_eq_left.mpr ht]
    have := card_le_card (union_subset_union ht (Subset.refl (System.union L)))
    omega

/-- When F has at least 102 originals, every run of more than 86 partners is
confined to F. A clean pivot on F is itself excluded from the cover. -/
lemma shared (hw : c.Witnessed) (hn : 759 ≤ S.card) (hl : maxLine S ≤ 41)
    (hc : 10 ≤ (cheap c).card) (hf : F.full) (hg : F.noLine)
    (ha : 102 ≤ (zeroSet S F).card ∧ (zeroSet S F).card ≤ 104) (hp : p ∈ zeroSet S F) (he : p ∉ highPoints S) :
    (S.card:ℤ)-18 ≤ (c.system.pivot p).count*86 + (c.system.pivot p).holes := by
  have hs := (mem_zeroSet.mp hp).1
  let U := (zeroSet S F).erase p
  have hu : U.card ≤ 103 := by unfold U; rw [card_erase_of_mem hp]; omega
  have h₁ := cheap_subset c hf hg (by omega)
  have h₂ : cheap c ⊆ S := filter_subset _ _
  have sup : Supports p (cheap c) F :=
    ⟨hf,(mem_zeroSet.mp hp).2,fun _ hq => (mem_zeroSet.mp (h₁ hq)).2⟩
  have bound := union_bound hu (c.system.strips p) (by
    intro T ht
    by_cases small : T.card ≤ 86
    · exact .inl small
    right
    obtain ⟨k,hk⟩ := even_size c hs ht
    obtain ⟨B,hb,hnl,ha'⟩ := long_support c hw (by omega) hs he ht (by omega)
    have common := cheap_subset c hb.1 hnl (by omega)
    have sup' : Supports p (cheap c) B :=
      ⟨hb.1,hb.2.1,fun _ hq => (mem_zeroSet.mp (common hq)).2⟩
    intro q hq
    obtain ⟨hne,hqs⟩ := mem_erase.mp (c.system.partners p hs T ht hq)
    exact mem_erase.mpr ⟨hne,mem_zeroSet.mpr
      ⟨hqs,sup.transfer hg h₂ hc sup' (hb.2.2 _ hq)⟩⟩)
  have hcov : (c.system.covered p).card ≤ 86*(c.system.strips p).length+17 := bound.1
  have hsc : c.system.covered p ⊆ S.erase p := by
    intro q hq
    obtain ⟨T,ht,hq⟩ := System.exists_strip hq
    exact c.system.partners p hs T ht hq
  have hsum := card_sdiff_add_card_eq_card hsc
  rw [card_erase_of_mem hs] at hsum
  rw [System.count,System.holes_card,System.holes]
  omega

lemma inside (hw : c.Witnessed) (hn : 759 ≤ S.card) (hl : maxLine S ≤ 41)
    (hc : 10 ≤ (cheap c).card) (hf : F.full) (hg : F.noLine)
    (ha : 102 ≤ (zeroSet S F).card ∧ (zeroSet S F).card ≤ 104) (hp : p ∈ zeroSet S F) :
    432 + 5*(defectDegree S p:ℤ) ≤
      6*(c.system.pivot p).charge + (if p ∈ highPoints S then 540 else 0) := by
  have hs := (mem_zeroSet.mp hp).1
  have := c.degree_le_holes hs
  have := c.system.charge_parity c.paths hs
  split
  · rw [Pivot.charge,System.count]
    omega
  next he =>
    have := shared c hw hn hl hc hf hg ha hp he
    unfold Pivot.charge at *
    omega

lemma outside102 (hf : F.full) (hg : F.noLine) (ha : (zeroSet S F).card = 102)
    (hp : p ∈ S \ zeroSet S F) :
    551 ≤ 6*(c.system.pivot p).charge +
      5*((defectNeighbors S p ∩ zeroSet S F).card:ℤ) := by
  have := outside c hf hg ha hp
  omega

private lemma cut_price {n outJ inJ extra H R X : ℤ} (hn : 759 ≤ n)
    (h₁ : (n-102)*551 ≤ 6*outJ+5*X)
    (h₂ : 102*432 + 5*(2*R + X) ≤ 6*inJ+extra)
    (hb : outJ + inJ + 648 ≤ 90*(n-H)) (hu : extra ≤ 540*H) (hr : 0 ≤ R) :
    False := by omega

theorem population101 (hw : c.Witnessed) (hn : 759 ≤ S.card) (hl : maxLine S ≤ 41)
    (hb : total c.system.pivots Pivot.charge + 648 ≤
      90*((S.card:ℤ) - (highPoints S).card))
    (cap : ∀ B : Form ℝ, B.full → B.noLine → (zeroSet S B).card ≤ 104)
    (hf : F.full) (hg : F.noLine) : (zeroSet S F).card ≤ 101 := by
  have hu₀ := cap F hf hg
  have hcap : (zeroSet S F).card ≤ 102 := by
    by_contra! hlarge
    have ha : 102 ≤ (zeroSet S F).card ∧ (zeroSet S F).card ≤ 104 := by omega
    have hc₀ := cheap_card c hn hl cap hb hf hg ha
    have low (q : Point) (hq : q ∈ S) (he : q ∉ highPoints S) :
        72 ≤ (c.system.pivot q).charge := by
      by_cases hz : q ∈ zeroSet S F
      · have := inside c hw hn hl hc₀ hf hg ha hz
        rw [ite_eq_right he] at this
        omega
      have ho : q ∈ offSet S F := mem_offSet.mpr
        ⟨hq,fun hx => hz (mem_zeroSet.mpr ⟨hq,hx⟩)⟩
      have := c.system.exterior_round hf hg ho
      omega
    have hprice := c.system.rounded_price hf hg (by decide) (by decide) low hb
    have hz := zero_add_off S F
    rcases show (zeroSet S F).card = 103 ∨ (zeroSet S F).card = 104 by omega with he|he <;>
      rw [he] at hprice <;> norm_num at hprice <;> omega
  by_contra! h
  let A := zeroSet S F
  have he : A.card = 102 := by unfold A; omega
  have ha : A ⊆ S := fun _ hx => (mem_zeroSet.mp hx).1
  have hc₀ := cheap_card c hn hl cap hb hf hg ⟨he.ge,by omega⟩
  have h₁ := sum_le_sum (s := S \ A) fun _ hp => outside102 c hf hg he hp
  have h₂ := sum_le_sum (s := A) fun _ hp => inside c hw hn hl hc₀ hf hg ⟨he.ge,by omega⟩ hp
  have hu : (∑ p ∈ A, if p ∈ highPoints S then (540:ℤ) else 0) ≤
      540*((highPoints S).card:ℤ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hm : A.filter (fun p => p ∈ highPoints S) ⊆ highPoints S :=
      fun _ hx => (mem_filter.mp hx).2
    have := card_le_card hm
    omega
  have hc : (∑ p ∈ S \ A, (defectNeighbors S p ∩ A).card) = cut S A := by
    rw [← card_defectBlock sdiff_subset,card_defectBlock_swap,cut]
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum,← Nat.cast_sum,hc,
    card_sdiff_of_subset ha,he] at h₁
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← Nat.cast_sum,sum_degree_cut ha,
    sum_add_distrib,← mul_sum,he] at h₂
  rw [System.total_charge,← sum_sdiff ha] at hb
  rw [Nat.cast_sub (by omega : 102 ≤ S.card)] at h₁
  push_cast at h₁ h₂
  exact cut_price (n := S.card) (by omega) h₁ h₂ hb hu (by omega)

theorem line_bound (hv : Violates S) (hn : 759 ≤ S.card) (hu : S.card < 794)
    (hl : maxLine S ≤ 41)
    (cap : ∀ B : Form ℝ, B.full → B.noLine → (zeroSet S B).card ≤ 104)
    (hb : total c.system.pivots Pivot.charge + 648 + 22*(richCost S:ℤ) ≤
      90*((S.card:ℤ) - (highPoints S).card)) : maxLine S ≤ 34 := by
  by_contra! h
  have := rich_line_cost S (by omega)
  have hs : (35:ℤ)*34 ≤ (maxLine S:ℤ)*((maxLine S:ℤ)-1) :=
    mul_le_mul (by omega) (by omega) (by decide) (by omega)
  have hb' : total c.system.pivots Pivot.charge + 13738 ≤
      90*((S.card:ℤ) - (highPoints S).card) := by omega
  have cap' (B : Form ℝ) (hB : B.full) (hL : B.noLine) : (zeroSet S B).card ≤ 85 := by
    have := c.system.population_limit (A := 86) hv (by omega) hB hL
      (by decide) (by decide) (fun _ => low c hn hl cap) hb' (by omega) (by omega)
    omega
  have ht : (∑ _p ∈ S \ highPoints S, (77:ℤ)) ≤
      ∑ p ∈ S \ highPoints S, (c.system.pivot p).charge := by
    apply sum_le_sum
    intro p hp
    obtain ⟨hs,he⟩ := mem_sdiff.mp hp
    have := span c hn hl (s := 82) (by decide) (a := 85) (by decide) cap' hs he
    have := (c.system.pivot p).holes_nn
    unfold Pivot.charge
    omega
  have hprice := ht.trans (c.system.subset_charge sdiff_subset)
  rw [sum_const,nsmul_eq_mul,clean_count] at hprice
  omega


/-- Equality in the exterior estimate at 89 forces every defect into the
support. For an odd charge there is at least one such neighbour. -/
lemma tight (hf : F.full) (hg : F.noLine) (ha : 100 ≤ (zeroSet S F).card)
    (hp : p ∈ S) (ho : p ∉ zeroSet S F) :
    89 ≤ (c.system.pivot p).charge ∧
    ((c.system.pivot p).charge = 89 → defectNeighbors S p ⊆ zeroSet S F) := by
  have hh : p ∈ offSet S F := mem_offSet.mpr
    ⟨hp,fun he => ho (mem_zeroSet.mpr ⟨hp,he⟩)⟩
  refine ⟨by have := c.system.exterior_round hf hg hh; omega,?_⟩
  intro he
  have hr : 0 ≤ c.rowHits p F := by
    have h := KyOrchardLosses.total_le (c.runs p) (f := fun _ => 0)
      (g := fun d => ((zeroSet S F ∩ d.rows p).card:ℤ)) (fun _ _ => by omega)
    rw [KyOrchardLosses.total_const,mul_zero] at h
    exact h
  have := c.exterior_rows hf hg hh
  have := c.system.holes_card p
  have hle : (c.system.holes p).card ≤ (zeroSet S F ∩ c.system.holes p).card := by
    unfold Pivot.charge at he
    omega
  exact (c.mandatory hp).trans
    ((eq_of_subset_of_card_le inter_subset_right hle).symm.subset.trans inter_subset_left)

private lemma sum_into {T : Finset Point} (ht : T ⊆ S) :
    (∑ p ∈ S, (defectNeighbors S p ∩ T).card) = ∑ p ∈ T, defectDegree S p := by
  rw [← card_defectBlock (Subset.refl S),card_defectBlock_swap,card_defectBlock ht]
  apply sum_congr rfl
  intro p hp
  have hs : defectNeighbors S p ⊆ S := fun _ hx =>
    (mem_defectPairs.mp ((mem_defectNeighbors (ht hp)).mp hx)).2.1
  rw [inter_eq_left.mpr hs,defectDegree]

/-- If there were fewer than ten common originals, too much defect
degree from outside the union would have to land on the intersection. -/
theorem overlap (hn : 759 ≤ S.card) (hu : S.card < 794) (hl : maxLine S ≤ 41)
    (hb : total c.system.pivots Pivot.charge + 648 ≤
      90*((S.card:ℤ) - (highPoints S).card))
    (cap : ∀ B : Form ℝ, B.full → B.noLine → (zeroSet S B).card ≤ 101)
    {B : Form ℝ} (hf : F.full) (hg : F.noLine) (ha : 100 ≤ (zeroSet S F).card)
    (hf' : B.full) (hg' : B.noLine) (ha' : 100 ≤ (zeroSet S B).card) :
    10 ≤ (zeroSet S F ∩ zeroSet S B).card := by
  let T := zeroSet S F ∩ zeroSet S B
  let U := zeroSet S F ∪ zeroSet S B
  have ht : T ⊆ S := fun _ hp => (mem_zeroSet.mp (mem_inter.mp hp).1).1
  have hs : U ⊆ S := union_subset (fun _ hp => (mem_zeroSet.mp hp).1)
    (fun _ hp => (mem_zeroSet.mp hp).1)
  have h₀ (p : Point) (hp : p ∈ S) :
      (359:ℤ) + (if p ∈ T then 3*(defectDegree S p:ℤ) else 0) ≤
        4*(c.system.pivot p).charge + (if p ∈ highPoints S then 360 else 0) +
        (if p ∈ U then 3 else 0) + (if p ∈ T then 100 else 0) +
        3*((defectNeighbors S p ∩ T).card:ℤ) := by
    by_cases tx : p ∈ T
    · have ux : p ∈ U := mem_union_left _ (mem_inter.mp tx).1
      rw [ite_eq_left tx,ite_eq_left tx,ite_eq_left ux]
      have := c.degree_le_holes hp
      split
      · rw [Pivot.charge,System.count]
        omega
      next hd =>
        have := span c hn hl (s := 100) (by decide) (a := 104) (by decide)
          (fun f h l => (cap f h l).trans (by decide)) hp hd
        unfold Pivot.charge at *
        omega
    rw [ite_eq_right tx,ite_eq_right tx]
    have hh : 89 ≤ (c.system.pivot p).charge := by
      by_cases h : p ∈ zeroSet S F
      · exact (tight c hf' hg' ha' hp (fun h' => tx (mem_inter.mpr ⟨h,h'⟩))).1
      exact (tight c hf hg ha hp h).1
    by_cases ux : p ∈ U
    · rw [ite_eq_left ux]
      split <;> omega
    by_cases he : (c.system.pivot p).charge = 89
    · have h₁ := (tight c hf hg ha hp (fun h => ux (mem_union_left _ h))).2 he
      have h₂ := (tight c hf' hg' ha' hp (fun h => ux (mem_union_right _ h))).2 he
      have sub : defectNeighbors S p ⊆ T := subset_inter h₁ h₂
      have := c.system.charge_parity c.paths hp
      have := degree_pos_of_even hp (by omega)
      rw [inter_eq_left.mpr sub,← defectDegree]
      split_ifs <;> omega
    split_ifs <;> omega
  have hsum := sum_le_sum h₀
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← sum_filter,← sum_filter,← sum_filter,← sum_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,filter_mem_eq_inter,
    inter_eq_right.mpr ht,inter_eq_right.mpr hs,inter_eq_right.mpr (highPoints_subset S),
    sum_const,sum_const,sum_const,sum_const,← mul_sum,← mul_sum,← mul_sum,
    ← Nat.cast_sum,← Nat.cast_sum,sum_into ht,← System.total_charge] at hsum
  simp only [nsmul_eq_mul] at hsum
  have hU : U.card ≤ 202 := (card_union_le _ _).trans
    (Nat.add_le_add (cap _ hf hg) (cap _ hf' hg'))
  change 10 ≤ T.card
  omega

/-- All supports with population at least 100 are confined to one set. -/
theorem common (hn : 759 ≤ S.card) (hu : S.card < 794) (hl : maxLine S ≤ 41)
    (hb : total c.system.pivots Pivot.charge + 648 ≤
      90*((S.card:ℤ) - (highPoints S).card))
    (cap : ∀ B : Form ℝ, B.full → B.noLine → (zeroSet S B).card ≤ 101) :
    ∃ U : Finset Point, U ⊆ S ∧ U.card ≤ 101 ∧
      ∀ B : Form ℝ, B.full → B.noLine → 100 ≤ (zeroSet S B).card → zeroSet S B ⊆ U := by
  by_cases ex : ∃ F : Form ℝ, F.full ∧ F.noLine ∧ 100 ≤ (zeroSet S F).card
  · obtain ⟨F,hf,hg,ha⟩ := ex
    refine ⟨zeroSet S F,fun _ hx => (mem_zeroSet.mp hx).1,cap F hf hg,?_⟩
    intro B hf' hg' ha'
    let T := zeroSet S F ∩ zeroSet S B
    have ht : 10 ≤ T.card := overlap c hn hu hl hb cap hf hg ha hf' hg' ha'
    have hs : T ⊆ S := fun _ hx => (mem_zeroSet.mp (mem_inter.mp hx).1).1
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < T.card by omega)
    have hF : Supports q T F := ⟨hf,(mem_zeroSet.mp (mem_inter.mp hq).1).2,
      fun _ hx => (mem_zeroSet.mp (mem_inter.mp hx).1).2⟩
    have hB : Supports q T B := ⟨hf',(mem_zeroSet.mp (mem_inter.mp hq).2).2,
      fun _ hx => (mem_zeroSet.mp (mem_inter.mp hx).2).2⟩
    intro x hx
    exact mem_zeroSet.mpr ⟨(mem_zeroSet.mp hx).1,hF.transfer hg hs ht hB (mem_zeroSet.mp hx).2⟩
  exact ⟨∅,empty_subset _,by simp,fun B hf hg ha => (ex ⟨B,hf,hg,ha⟩).elim⟩

end Orchard.Outer
