module

public import Orchard.DepthBound

/-!
# The 102-point cut with parity on both sides

Use the exterior and interior price estimates of KyOrchard.CrossCap and
KyOrchard.CrossCut with the parity of each charge retained.  If the
number of originals is even, all 102 interior terms gain a unit. If it
is odd, the exterior charge cannot be 91. This works down to 792.
-/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
open KyOrchard KyOrchard.RealRows
open KyOrchardPlane (Form)
open KyOrchardLosses (total)
open KyOrchardTail (Pivot)

namespace Orchard.Edge

variable {S : Finset Point} {p : Point} {F : Form ℝ} (c : ArrangementRuns S)

private lemma span (hn : 792 ≤ S.card) (hl : maxLine S ≤ 41)
    {s : ℤ} (hs : 98 ≤ s) {a : ℕ} (has : 2*((a-3)/2:ℕ) ≤ s)
    (cap : ∀ B : Form ℝ, B.full → B.noLine → (zeroSet S B).card ≤ a)
    (hp : p ∈ S) (he : p ∉ highPoints S) :
    791 ≤ (c.system.pivot p).count*s + (c.system.pivot p).holes := by
  have ht := clean_span c (s := s) (by omega) hp he (by omega) (by
    intro B hb hl' k hk
    have := cap B hb hl'
    omega)
  omega

/-- A sufficiently long strip at a clean pivot has a line-free
support, and all four additional smooth points count. -/
lemma long_support (hw : c.Witnessed) (hn : 2 ≤ S.card) (hp : p ∈ S)
    (he : p ∉ highPoints S) {T : Finset Point} (ht : T ∈ c.system.strips p)
    (hm : 2 * maxLine S < T.card) :
    ∃ B : Form ℝ, Supports p T B ∧ B.noLine ∧ T.card + 4 ≤ (zeroSet S B).card := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
  have h := c.valid p hp d hd
  have hh := h.path
  rcases hh.classify with ⟨B,hb,hl⟩|ht|⟨_,_,_,hx,_⟩|⟨_,_,_,l,hi,_,_,hs⟩
  · have ht := h.four_smooth_rows (hw p hp d hd).1 hb hl
    have := smooth_add_singular S B
    exact ⟨B,hb,hl,by omega⟩
  · have := ht.card_le hn (hh.subset.trans (erase_subset _ _))
    omega
  · exact (he hx).elim
  have := hh.pair_bound (Subset.refl d.partners) l hs
  have := line_le_max hn hi
  omega

theorem bootstrap (hw : c.Witnessed) (hv : Violates S) (hn : 792 ≤ S.card) (hl : maxLine S ≤ 41)
    (hb : total c.system.pivots Pivot.charge + 648 ≤
      90*((S.card:ℤ) - (highPoints S).card)) :
    (∀ q ∈ S, q ∉ highPoints S → (if S.card = 792 then (71:ℤ) else 72) ≤ (c.system.pivot q).charge) ∧
    ∀ F : Form ℝ, F.full → F.noLine → (zeroSet S F).card ≤ 102 := by
  have cap₁ (B : Form ℝ) (hB : B.full) (hL : B.noLine) : (zeroSet S B).card ≤ 117 := by
    have h := c.system.population_limit (A := 118) (m := 0) hv (by omega) hB hL
      (by decide) (by decide) (fun q _ _ => c.system.charge_nonneg q) hb (by omega) (by omega)
    omega
  have low₀ (q : Point) (hq : q ∈ S) (he : q ∉ highPoints S) :
      56 ≤ (c.system.pivot q).charge := by
    have := span c hn hl (s := 114) (by decide) (a := 117) (by decide) cap₁ hq he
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
  have cap₂ (B : Form ℝ) (hB : B.full) (hL : B.noLine) : (zeroSet S B).card ≤ 103 := by
    have h := c.system.population_limit (A := 105) hv (by omega) hB hL
      (by decide) (by decide) low₁ hb (by omega) (by omega)
    by_contra! hlarge
    have hprice := c.system.rounded_price hB hL (by decide) (by decide) low₁ hb
    rw [show (8*((zeroSet S B).card:ℤ)+8)/9 = 93 by omega] at hprice
    have := zero_add_off S B
    omega
  have low₂ (q : Point) (hq : q ∈ S) (he : q ∉ highPoints S) :
      (if S.card = 792 then (71:ℤ) else 72) ≤ (c.system.pivot q).charge := by
    have lim : ∀ i ∈ (c.system.pivot q).sizes, (i:ℤ) ≤ 98 := by
      intro i hi
      obtain ⟨T,ht,rfl⟩ := c.system.mem_sizes.mp hi
      by_contra! hlarge
      obtain ⟨k,hk⟩ := even_size c hq ht
      obtain ⟨B,hb',hl',hc⟩ := long_support c hw (by omega) hq he ht (by omega)
      have := cap₂ B hb'.1 hl'
      omega
    have := (c.system.pivot q).span_le lim
    have cov := c.system.covers hq
    unfold Pivot.Covers at cov
    have := (c.system.pivot q).holes_nn
    unfold Pivot.charge
    split <;> omega
  refine ⟨low₂,?_⟩
  intro F hf hg
  by_contra! hlarge
  have := cap₂ F hf hg
  have low (q : Point) (hq : q ∈ S) (he : q ∉ highPoints S) :
      71 ≤ (c.system.pivot q).charge := by
    have := low₂ q hq he
    omega
  have hprice := c.system.rounded_price hf hg (by decide) (by decide) low hb
  rw [show (8*((zeroSet S F).card:ℤ)+8)/9 = 92 by omega] at hprice
  have := zero_add_off S F
  omega

/-- At price 91 all holes have to be on F. In that case parity supplies
a defective neighbour on the other side of the cut. -/
lemma outside (hf : F.full) (hg : F.noLine) (ha : (zeroSet S F).card = 102)
    (hp : p ∈ S \ zeroSet S F) :
    368 - ((S.card:ℤ)-1)%2 ≤ 4*(c.system.pivot p).charge +
      3*((defectNeighbors S p ∩ zeroSet S F).card:ℤ) := by
  obtain ⟨hs,hp⟩ := mem_sdiff.mp hp
  have ho : p ∈ offSet S F := mem_offSet.mpr
    ⟨hs,fun he => hp (mem_zeroSet.mpr ⟨hs,he⟩)⟩
  have hprice := c.system.exterior_round hf hg ho
  have hx := c.system.charge_parity c.paths hs
  by_cases high : 92 ≤ (c.system.pivot p).charge
  · omega
  have he := c.exterior_rows hf hg ho
  have hr : 0 ≤ c.rowHits p F := by
    have h := KyOrchardLosses.total_le (c.runs p) (f := fun _ => 0)
      (g := fun d => ((zeroSet S F ∩ d.rows p).card:ℤ)) (fun _ _ => by omega)
    rw [KyOrchardLosses.total_const,mul_zero] at h
    exact h
  have hh := c.system.holes_card p
  have sub : c.system.holes p ⊆ zeroSet S F := by
    have hh' : (c.system.holes p).card ≤ (zeroSet S F ∩ c.system.holes p).card := by
      unfold Pivot.charge at *
      omega
    exact (eq_of_subset_of_card_le inter_subset_right hh').symm.subset.trans inter_subset_left
  rw [inter_eq_left.mpr ((c.mandatory hs).trans sub),← defectDegree]
  have := degree_parity hs
  have : 0 < S.card := card_pos.mpr ⟨p,hs⟩
  omega

/-- If a cubic contains 102 originals, then the exterior price of
91 forces ten originals of price less than 89. All of them lie on
every line-free cubic with at least 100 originals. -/
def cheap (c : ArrangementRuns S) : Finset Point :=
  S.filter fun p => (c.system.pivot p).charge < 89

lemma cheap_card (hn : 792 ≤ S.card)
    (hb : total c.system.pivots Pivot.charge + 648 ≤
      90*((S.card:ℤ) - (highPoints S).card))
    (hf : F.full) (hg : F.noLine) (ha : (zeroSet S F).card = 102) :
    10 ≤ (cheap c).card := by
  have h (q : Point) (hq : q ∈ S) :
      (91:ℤ) ≤ (c.system.pivot q).charge + (if q ∈ cheap c then 89 else 0) +
        (if q ∈ zeroSet S F then 2 else 0) := by
    by_cases hz : q ∈ zeroSet S F
    · rw [ite_eq_left hz]
      have := c.system.charge_nonneg q
      simp only [cheap,mem_filter,hq,true_and]
      split <;> omega
    have ho : q ∈ offSet S F := mem_offSet.mpr
      ⟨hq,fun he => hz (mem_zeroSet.mpr ⟨hq,he⟩)⟩
    have := c.system.exterior_round hf hg ho
    split_ifs <;> omega
  have hc : cheap c ⊆ S := filter_subset _ _
  have ha' : zeroSet S F ⊆ S := fun _ hx => (mem_zeroSet.mp hx).1
  have hs := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr hc,inter_eq_right.mpr ha',
    sum_const,sum_const,sum_const,ha,← System.total_charge] at hs
  simp only [nsmul_eq_mul] at hs
  omega

lemma cheap_subset (hf : F.full) (hg : F.noLine) (ha : 100 ≤ (zeroSet S F).card) :
    cheap c ⊆ zeroSet S F := by
  intro q hq
  obtain ⟨hs,he⟩ := mem_filter.mp hq
  refine mem_zeroSet.mpr ⟨hs,?_⟩
  by_contra h
  have := c.system.exterior_round hf hg (mem_offSet.mpr ⟨hs,h⟩)
  omega

/-- Strips contained in U can overlap arbitrarily. The cost of the
extra seven points is paid once for their entire union. -/
lemma union_bound {U : Finset Point} (hu : U.card ≤ 101) (L : List (Finset Point))
    (h : ∀ T ∈ L, T.card ≤ 94 ∨ T ⊆ U) :
    (System.union L).card ≤ 94*L.length+7 ∧
      (U ∪ System.union L).card ≤ 94*L.length+101 := by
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

/-- When F has 102 originals, every run of more than 94 partners is
confined to F. A clean pivot on F is itself excluded from the cover. -/
lemma shared (hw : c.Witnessed) (hn : 792 ≤ S.card) (hl : maxLine S ≤ 41)
    (hc : 10 ≤ (cheap c).card) (hf : F.full) (hg : F.noLine)
    (ha : (zeroSet S F).card = 102) (hp : p ∈ zeroSet S F) (he : p ∉ highPoints S) :
    (S.card:ℤ)-8 ≤ (c.system.pivot p).count*94 + (c.system.pivot p).holes := by
  have hs := (mem_zeroSet.mp hp).1
  let U := (zeroSet S F).erase p
  have hu : U.card ≤ 101 := by simp [U,card_erase_of_mem hp,ha]
  have h₁ := cheap_subset c hf hg (by omega)
  have h₂ : cheap c ⊆ S := filter_subset _ _
  have sup : Supports p (cheap c) F :=
    ⟨hf,(mem_zeroSet.mp hp).2,fun _ hq => (mem_zeroSet.mp (h₁ hq)).2⟩
  have bound := union_bound hu (c.system.strips p) (by
    intro T ht
    by_cases small : T.card ≤ 94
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
  have hcov : (c.system.covered p).card ≤ 94*(c.system.strips p).length+7 := bound.1
  have hsc : c.system.covered p ⊆ S.erase p := by
    intro q hq
    obtain ⟨T,ht,hq⟩ := System.exists_strip hq
    exact c.system.partners p hs T ht hq
  have hsum := card_sdiff_add_card_eq_card hsc
  rw [card_erase_of_mem hs] at hsum
  rw [System.count,System.holes_card,System.holes]
  omega

lemma inside (hw : c.Witnessed) (hn : 792 ≤ S.card) (hl : maxLine S ≤ 41)
    (hc : 10 ≤ (cheap c).card) (hf : F.full) (hg : F.noLine)
    (ha : (zeroSet S F).card = 102) (hp : p ∈ zeroSet S F) :
    288 + ((S.card:ℤ)-1)%2 + 3*(defectDegree S p:ℤ) ≤
      4*(c.system.pivot p).charge + (if p ∈ highPoints S then 360 else 0) := by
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

private lemma cut_price {n outJ inJ extra H R X : ℤ} (hn : 792 ≤ n)
    (h₁ : (n-102)*(368-(n-1)%2) ≤ 4*outJ+3*X)
    (h₂ : 102*(288+(n-1)%2) + 3*(2*R + X) ≤ 4*inJ+extra)
    (hb : outJ + inJ + 648 ≤ 90*(n-H)) (hu : extra ≤ 360*H) (hr : 0 ≤ R) :
    False := by
  rcases show (n-1)%2 = 0 ∨ (n-1)%2 = 1 by omega with hpar|hpar <;>
    rw [hpar] at h₁ h₂ <;> omega

theorem population101 (hw : c.Witnessed) (hn : 792 ≤ S.card) (hl : maxLine S ≤ 41)
    (hb : total c.system.pivots Pivot.charge + 648 ≤
      90*((S.card:ℤ) - (highPoints S).card)) (hf : F.full) (hg : F.noLine) :
    (zeroSet S F).card ≤ 102 → (zeroSet S F).card ≤ 101 := by
  intro hcap
  by_contra! h
  let A := zeroSet S F
  have he : A.card = 102 := by unfold A; omega
  have ha : A ⊆ S := fun _ hx => (mem_zeroSet.mp hx).1
  have hc₀ := cheap_card c hn hb hf hg he
  have h₁ := sum_le_sum (s := S \ A) fun _ hp => outside c hf hg he hp
  have h₂ := sum_le_sum (s := A) fun _ hp => inside c hw hn hl hc₀ hf hg he hp
  have hu : (∑ p ∈ A, if p ∈ highPoints S then (360:ℤ) else 0) ≤
      360*((highPoints S).card:ℤ) := by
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

end Orchard.Edge
