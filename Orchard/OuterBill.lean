module

public import Orchard.OuterStrip

/-!
# The charge bound with two-column margins

Each defective pair is missing at both ends. Neither direction can have a
positive column score. On a triple the two partners have a common
forward score. A second transfer using the third point allows the pivot
to take advantage of both reverse scores being small at the same time.
-/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
open KyOrchard KyOrchard.RealRows
open KyOrchard.Dual (Spans)
open KyOrchardPlane (Form)
open KyOrchardLosses (total)
open KyOrchardTail (Pivot)

namespace Orchard.Outer

variable {S : Finset Point} {p : Point} {d : Run}

variable {q r : Point}

/-- At a fixed pivot the two partners have exactly the same score. -/
lemma partner_le (h : Regular S p q r) : value S p q ≤ value S p r := by
  by_cases hz : value S p q = 0
  · omega
  obtain ⟨d,i,hd,he⟩ := witness hz
  have hi := hd.bound
  rw [he,h.unique hd.regular]
  exact column_score hd.valid.flip hd.traced.flip (by change i < d.m; omega)

lemma partner_eq (h : Regular S p q r) : value S p q = value S p r :=
  le_antisymm (partner_le h) (partner_le h.swap_last)

def transfer (S : Finset Point) (p q : Point) : ℕ :=
  if h : ∃ r, Regular S p q r then value S p q + max (value S p q) (value S h.choose p)
  else 0

lemma transfer_eq (h : Regular S p q r) :
    transfer S p q = value S p q + max (value S p q) (value S r p) := by
  have he : ∃ r, Regular S p q r := ⟨r,h⟩
  rw [transfer,dite_eq_left he,he.choose_spec.unique h]

lemma transfer_bounds (S : Finset Point) (p x : Point) :
    2 * value S p x ≤ transfer S p x ∧ transfer S p x ≤ 26 := by
  have := value_le S p x
  unfold transfer
  split
  next h =>
    have := value_le S h.choose p
    omega
  next h =>
    by_cases hv : value S p x = 0
    · omega
    obtain ⟨_,_,hi,_⟩ := witness hv
    exact (h ⟨_,hi.regular⟩).elim

lemma transfer_zero (h : (p,x) ∈ defectPairs S) : transfer S p x = 0 := by
  rw [transfer,dite_eq_right]
  rintro ⟨r,hr⟩
  exact (mem_defectPairs.mp h).2.2.2 hr.card

def weight (S : Finset Point) (p x : Point) : ℕ :=
  (if p ∈ highPoints S then 2 else 26) + transfer S x p - transfer S p x

lemma weight_le (S : Finset Point) (p x : Point) : weight S p x ≤ 52 := by
  have := transfer_bounds S x p
  unfold weight
  split <;> omega

/-- For forward score A and opposite scores B,C this is the exact payment
on a column at a clean pivot. The terms involving max couple the partners. -/
lemma column_eq (h : Regular S p q r) (he : p ∉ highPoints S) :
    weight S p q + weight S p r + 2 * value S p q +
      max (value S p q) (value S r p) + max (value S p q) (value S q p) =
    52 + mix (value S q p) (value S r p) := by
  have hq := (transfer_bounds S p q).2
  have hr := (transfer_bounds S p r).2
  rw [weight,weight,ite_eq_right he]
  rw [transfer_eq h,transfer_eq h.swap_last,← partner_eq h] at *
  rw [transfer_eq h.swap,transfer_eq h.swap_last.swap,← partner_eq h.swap_last.swap,
    ← partner_eq h.swap,max_comm (value S r p) (value S q p),mix]
  omega

lemma column_le (h : Regular S p q r) (he : p ∉ highPoints S) :
    weight S p q + weight S p r + 2 * value S p q ≤ 78 := by
  have hx := column_eq h he
  have hq := value_le S q p
  have hr := value_le S r p
  unfold mix at hx
  omega

lemma high_bound (h : d.Valid S p) (ht : d.Traced S p) (he : p ∈ highPoints S)
    (hsize : S.card < 794) :
    ∑ x ∈ d.partners, weight S p x ≤ 1812 := by
  have h₁ (x : Point) (_ : x ∈ d.partners) : weight S p x + 2 * value S p x ≤ 28 := by
    rw [weight,ite_eq_left he]
    have := transfer_bounds S x p
    have := transfer_bounds S p x
    omega
  have hh := sum_le_sum h₁
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,h.card] at hh
  by_cases hm : d.m < 35
  · have hc : 2*d.m*39 ≤ 1812 + outgoing d.m := short_test ⟨d.m,hm⟩
    have := score_sum h ht
    omega
  have hs := card_le_card (h.path.subset.trans (erase_subset _ _))
  rw [h.card] at hs
  have hg := h.trimmed (value S p) (t := 0) (r := 13) (by omega) (by
    intro i hi
    obtain ⟨h₀,h₁⟩ := mem_Ico.mp hi
    have hu : 13 ≤ score i (d.m-1-i) :=
      (full_score (by omega)).ge
    exact ⟨hu.trans (column_score h ht (by omega)),hu.trans (column_score h.flip ht.flip
      (by change i < d.m; omega))⟩)
  omega

/-- A higher payment is allowed only at a pivot in U, and only on
partners from U whose individual payments are at most 26. -/
def Allowed (S : Finset Point) (p : Point) (U T : Finset Point) : Prop :=
  (∑ x ∈ T, weight S p x) ≤ 1812 ∨
  (p ∈ U ∧ T ⊆ U.filter (fun x => weight S p x ≤ 26) ∧
   (∑ x ∈ T, weight S p x) ≤ 1921)

lemma clean_bound (h : d.Valid S p) (ht : d.Traced S p) (ho : d.OneSided S)
    (hs : Spans S) (hn : 2 ≤ S.card) (he : p ∉ highPoints S)
    (hl : maxLine S ≤ 34)
    {U : Finset Point}
    (hb : ∀ F : Form ℝ, F.full → F.noLine → (zeroSet S F).card ≤ 101)
    (hu : ∀ F : Form ℝ, F.full → F.noLine → 100 ≤ (zeroSet S F).card → zeroSet S F ⊆ U) :
    Allowed S p U d.partners := by
  have hw := score_sum h ht
  have hp (i : ℕ) (hi : i ∈ range d.m) :=
    column_le (h.central i (mem_range.mp hi)) he
  rw [h.sum_partners] at hw
  have heq : (∑ i ∈ range d.m, (value S p (d.q i) + value S p (d.r i))) =
      ∑ i ∈ range d.m, 2 * value S p (d.q i) := by
    apply sum_congr rfl
    intro i hi
    rw [partner_eq (h.central i (mem_range.mp hi)),two_mul]
  rw [heq] at hw
  rcases le_or_gt d.m 34 with hm | hm
  · have hc : 2*d.m*39 ≤ 1812 + outgoing d.m := short_test ⟨d.m,by omega⟩
    left
    rw [h.sum_partners]
    have hh := sum_le_sum hp
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul] at hh
    omega
  have hex : ∃ F : Form ℝ, Supports p d.partners F ∧ F.noLine := by
    have hc := h.card
    have hh := h.path
    rcases hh.classify with ⟨B,hb,hl'⟩|ht|⟨_,_,_,hx,_⟩|⟨_,_,_,l,hi,_,_,hs'⟩
    · exact ⟨B,hb,hl'⟩
    · have := ht.card_le hn (hh.subset.trans (erase_subset _ _))
      omega
    · exact (he hx).elim
    have := hh.pair_bound (Subset.refl d.partners) l hs'
    have := line_le_max hn hi
    omega
  obtain ⟨F,hf,hline⟩ := hex
  let I := Ico 2 (d.m-2)
  have hi : I ⊆ range d.m := fun i hi => mem_range.mpr (by have := mem_Ico.mp hi; omega)
  have hi' : I.card = d.m-4 := by unfold I; rw [Nat.card_Ico]; omega
  have hj (i : ℕ) (hit : i ∈ range d.m) :
      weight S p (d.q i) + weight S p (d.r i) + 2 * value S p (d.q i) +
        (if i ∈ I then 52 else 0) ≤
      78 + (if i ∈ I then mix (value S (d.q i) p) (value S (d.r i) p) else 0) := by
    split
    next hI =>
      have := mem_Ico.mp hI
      have hx := column_eq (h.central i (mem_range.mp hit)) he
      have hu := column_score h ht (mem_range.mp hit)
      rw [full_score (by omega)] at hu
      omega
    simpa using hp i hit
  have hh := sum_le_sum hj
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib (f := fun _ => 78),← sum_filter,
    ← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hi,sum_const,sum_const,hi',card_range,
    smul_eq_mul,smul_eq_mul] at hh
  unfold I at hh
  have finish {r : ℕ} (hr : r ≤ 1) (ha : (zeroSet S F).card ≤ 99+2*r) :
      (∑ x ∈ d.partners, weight S p x) ≤ 1812 + 109*r := by
    have := smooth_add_singular S F
    have hc := curve_bound h ht ho hs hf hline hr (by omega) hm
    rw [h.sum_partners]
    omega
  by_cases ha : (zeroSet S F).card ≤ 99
  · exact .inl (finish (r := 0) (by decide) ha)
  have sub := hu F hf.1 hline (by omega)
  refine .inr ⟨sub (mem_zeroSet.mpr ⟨(h.central 0 (by omega)).p_mem,hf.2.1⟩),?_,
    finish (r := 1) (by decide) (hb F hf.1 hline)⟩
  intro x hx
  have hx' := mem_erase.mp (h.path.subset hx)
  refine mem_filter.mpr ⟨sub (mem_zeroSet.mpr ⟨hx'.2,hf.2.2 _ hx⟩),?_⟩
  have full : 13 ≤ value S p x := by
    rcases Run.partners_cases hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · have h' := column_score h ht hi
      rw [full_score (by omega)] at h'
      exact h'
    have h' := column_score h.flip ht.flip (i := i) hi
    change score i (d.m-1-i) ≤ value S p (d.r i) at h'
    rw [full_score (by omega)] at h'
    exact h'
  have := transfer_bounds S p x
  have := transfer_bounds S x p
  rw [weight,ite_eq_right he]
  omega

variable (c : ArrangementRuns S)

lemma holes (hp : p ∈ S) :
    (∑ x ∈ c.system.holes p, weight S p x) + 26 * defectDegree S p ≤
      (c.system.holes p).card * 52 := by
  have one (x : Point) (_ : x ∈ c.system.holes p) :
      weight S p x + (if x ∈ defectNeighbors S p then 26 else 0) ≤ 52 := by
    split
    next h =>
      have hd := (mem_defectNeighbors hp).mp h
      rw [weight,transfer_zero (defectPairs_symm hd)]
      split <;> omega
    exact weight_le S p x
  have hb := sum_le_sum one
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (c.mandatory hp),
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_comm _ 26] at hb
  exact hb

/-- Count the extra 109 only once. After one exceptional strip, the
whole of its possible support costs at most 2626 = 1812 + 814. -/
lemma union_price {U : Finset Point} (hu : U.card ≤ 101) (L : List (Finset Point))
    (h : ∀ T ∈ L, Allowed S p U T) :
    let V := U.filter (fun x => weight S p x ≤ 26)
    (∑ x ∈ System.union L, weight S p x) ≤ L.length*1812 + (if p ∈ U then 109 else 0) ∧
    ((∑ x ∈ System.union L, weight S p x) ≤ L.length*1812 ∨
      (∑ x ∈ V ∪ System.union L, weight S p x) ≤ L.length*1812 + 814) := by
  let V := U.filter (fun x => weight S p x ≤ 26)
  have hv : (∑ x ∈ V, weight S p x) ≤ 2626 := by
    have hs := card_le_card (show V ⊆ U from filter_subset _ _)
    have hb := sum_le_sum (s := V) (fun x hx => (show weight S p x ≤ 26 from
      (mem_filter.mp hx).2))
    rw [sum_const,smul_eq_mul] at hb
    omega
  have add (A B : Finset Point) :
      (∑ x ∈ A ∪ B, weight S p x) ≤ (∑ x ∈ A, weight S p x) + ∑ x ∈ B, weight S p x :=
    by rw [← sum_union_inter]; exact Nat.le_add_right _ _
  change _ ∧ (_ ∨ (∑ x ∈ V ∪ System.union L, weight S p x) ≤ _)
  induction L with
  | nil => simp [System.union]
  | cons T L ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    rw [System.union,List.length_cons]
    have ha := add T (System.union L)
    rcases h T (List.mem_cons_self ..) with ht|⟨hp,ht,hc⟩
    · rw [union_left_comm V]
      have := add T (V ∪ System.union L)
      omega
    rw [← union_assoc,union_eq_left.mpr (show T ⊆ V from ht)]
    have := add V (System.union L)
    have hsub := sum_le_sum_of_subset (f := weight S p)
      (union_subset_union (show T ⊆ V from ht) (Subset.refl (System.union L)))
    rw [ite_eq_left hp]
    omega

lemma account (hp : p ∈ S)
    {U : Finset Point} (hu : U.card ≤ 101)
    (hd : ∀ d ∈ c.runs p, Allowed S p U d.partners) :
    8 * (∑ x ∈ S.erase p, (weight S p x : ℤ)) + 1604*(defectDegree S p : ℤ) ≤
      1812 * (c.system.pivot p).charge + (if p ∈ U then 872 else 0) := by
  have hc : (∑ x ∈ c.system.covered p, weight S p x) ≤ (c.runs p).length*1812 +
      (if p ∈ U then 109 else 0) := by
    have h := union_price (p := p) (S := S) hu (c.system.strips p) (by
      intro T ht
      obtain ⟨d,hd',rfl⟩ := List.mem_map.mp ht
      exact hd d hd')
    simpa only [System.covered,ArrangementRuns.system,List.length_map] using h.1
  have hsub : c.system.covered p ⊆ S.erase p := by
    intro x hx
    obtain ⟨T,ht,hx⟩ := System.exists_strip hx
    exact c.system.partners p hp T ht hx
  have hs : (∑ x ∈ c.system.holes p, weight S p x) +
      (∑ x ∈ c.system.covered p, weight S p x) = ∑ x ∈ S.erase p, weight S p x :=
    sum_sdiff hsub
  have h₁ := holes c hp
  have h₂ : defectDegree S p ≤ (c.system.holes p).card := card_le_card (c.mandatory hp)
  have hi : 8 * (∑ x ∈ S.erase p, weight S p x) + 1604*defectDegree S p ≤
      1812 * (8*(c.runs p).length + (c.system.holes p).card) + (if p ∈ U then 872 else 0) := by
    split_ifs at * <;> omega
  rw [Pivot.charge,System.holes_card,System.count]
  simp only [ArrangementRuns.system,List.length_map] at *
  split_ifs at * <;> exact_mod_cast hi

theorem reverse (hs : Spans S) (hn : 2 ≤ S.card) (hsize : S.card < 794) (hw : c.Witnessed)
    (hl : maxLine S ≤ 34)
    (hb : ∀ F : Form ℝ, F.full → F.noLine → (zeroSet S F).card ≤ 101)
    {U : Finset Point} (hsu : U ⊆ S) (hcard : U.card ≤ 101)
    (hu : ∀ F : Form ℝ, F.full → F.noLine → 100 ≤ (zeroSet S F).card → zeroSet S F ⊆ U) :
    (208 * (S.card:ℤ) - 192 * (highPoints S).card) * ((S.card:ℤ) - 1) +
      3208 * (defects S:ℤ) ≤ 1812 * total c.system.pivots Pivot.charge + 88072 := by
  have hl₀ := ordered_cost S (fun p x => (weight S p x:ℤ) - 2) (fun p x => transfer S p x) 24 (by
    intro p hp x hx
    unfold weight
    split_ifs <;> omega)
  have fix (p : Point) (hp : p ∈ S) :
      (∑ x ∈ S.erase p, ((weight S p x:ℤ) - 2)) =
        (∑ x ∈ S.erase p, (weight S p x:ℤ)) - ((S.card:ℤ)-1)*2 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    have := card_erase_add_one hp
    omega
  rw [sum_congr rfl fix,sum_sub_distrib,sum_const,nsmul_eq_mul] at hl₀
  have hh := sum_le_sum (s := S) (fun p hp => account c hp hcard (by
    intro d hd
    obtain ⟨ho,ht⟩ := hw p hp d hd
    have hv := c.valid p hp d hd
    by_cases he : p ∈ highPoints S
    · exact .inl (high_bound hv ht he hsize)
    exact clean_bound hv ht ho hs hn he hl hb hu))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← Nat.cast_sum,
    sum_defectDegree,Nat.cast_mul,Nat.cast_ofNat,← System.total_charge,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr hsu,sum_const,nsmul_eq_mul] at hh
  linarith only [hl₀,hh,show (U.card:ℤ) ≤ 101 by omega]

end Orchard.Outer
