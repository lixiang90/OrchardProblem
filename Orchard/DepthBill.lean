module

public import Orchard.DepthStrip

/-!
# Charging ordered pairs and defective neighbours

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

namespace Orchard.Depth

variable {S : Finset Point} {p : Point} {d : Run}

variable {q r : Point}

/-- At a fixed pivot the two partners have exactly the same score. -/
lemma partner_le (h : Regular S p q r) : value S p q ≤ value S p r := by
  by_cases hz : value S p q = 0
  · omega
  obtain ⟨d,i,hd,he⟩ := witness hz
  have hi := hd.bound
  rw [he,h.unique hd.regular]
  exact column_score hd.valid.flip hd.traced.flip (by change i+1 < d.m; omega)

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
    2 * value S p x ≤ transfer S p x ∧ transfer S p x ≤ 24 := by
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
  (if p ∈ highPoints S then 0 else 28) + transfer S x p - transfer S p x

lemma weight_le (S : Finset Point) (p x : Point) : weight S p x ≤ 52 := by
  have := transfer_bounds S x p
  unfold weight
  split <;> omega

/-- For forward score A and opposite scores B,C this is the exact payment
on a column at a clean pivot. The terms involving max couple the partners. -/
lemma column_eq (h : Regular S p q r) (he : p ∉ highPoints S) :
    weight S p q + weight S p r + 2 * value S p q +
      max (value S p q) (value S r p) + max (value S p q) (value S q p) =
    56 + mix (value S q p) (value S r p) := by
  have hq := (transfer_bounds S p q).2
  have hr := (transfer_bounds S p r).2
  rw [weight,weight,ite_eq_right he]
  rw [transfer_eq h,transfer_eq h.swap_last,← partner_eq h] at *
  rw [transfer_eq h.swap,transfer_eq h.swap_last.swap,← partner_eq h.swap_last.swap,
    ← partner_eq h.swap,max_comm (value S r p) (value S q p),mix]
  omega

lemma column_le (h : Regular S p q r) (he : p ∉ highPoints S) :
    weight S p q + weight S p r + 2 * value S p q ≤ 80 := by
  have hx := column_eq h he
  have hq := value_le S q p
  have hr := value_le S r p
  unfold mix at hx
  omega

lemma high_bound (h : d.Valid S p) (ht : d.Traced S p) (he : p ∈ highPoints S) :
    ∑ x ∈ d.partners, weight S p x ≤ 2120 := by
  have h₁ (x : Point) (_ : x ∈ d.partners) : weight S p x + 2 * value S p x ≤ 24 := by
    rw [weight,ite_eq_left he]
    have := transfer_bounds S x p
    have := transfer_bounds S p x
    omega
  have hh := sum_le_sum h₁
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,h.card] at hh
  by_cases hm : d.m < 36
  · omega
  have hg := h.trimmed (value S p) (t := 18) (r := 12) (by omega) (by
    intro i hi
    obtain ⟨h₀,h₁⟩ := mem_Ico.mp hi
    have hu : 12 ≤ score i (d.m-1-i) :=
      (show 12 ≤ score 18 18 by decide).trans (score_mono h₀ (by omega))
    exact ⟨hu.trans (column_score h ht (by omega)),hu.trans (column_score h.flip ht.flip
      (by change i < d.m; omega))⟩)
  omega

lemma supported (h : d.Valid S p) (hn : 2 ≤ S.card) (he : p ∉ highPoints S)
    (hl : maxLine S ≤ 37) (hm : 38 ≤ d.m) :
    ∃ F : Form ℝ, Supports p d.partners F ∧ F.noLine := by
  have hc := h.card
  have hp := h.path
  rcases hp.classify with ⟨F,hf,hg⟩|hb|⟨_,_,_,hh,_⟩|⟨_,_,_,l,hi,_,_,ht⟩
  · exact ⟨F,hf,hg⟩
  · have := hb.card_le hn (hp.subset.trans (erase_subset _ _))
    omega
  · exact (he hh).elim
  · have := hp.pair_bound (Subset.refl d.partners) l ht
    have := line_le_max hn hi
    omega

lemma clean_bound (h : d.Valid S p) (ht : d.Traced S p) (ho : d.OneSided S)
    (hs : Spans S) (hn : 2 ≤ S.card) (he : p ∉ highPoints S)
    (hl : maxLine S ≤ 37)
    (hb : ∀ F : Form ℝ, F.full → F.noLine → (smoothSet S F).card ≤ 101) :
    ∑ x ∈ d.partners, weight S p x ≤ 2120 := by
  have hw := score_sum h ht
  have hp (i : ℕ) (hi : i ∈ range d.m) :=
    column_le (h.central i (mem_range.mp hi)) he
  rw [h.sum_partners] at hw ⊢
  have heq : (∑ i ∈ range d.m, (value S p (d.q i) + value S p (d.r i))) =
      ∑ i ∈ range d.m, 2 * value S p (d.q i) := by
    apply sum_congr rfl
    intro i hi
    rw [partner_eq (h.central i (mem_range.mp hi)),two_mul]
  rw [heq] at hw
  rcases le_or_gt d.m 37 with hm | hm
  · have hc : 2*d.m*40 ≤ 2120 + outgoing d.m := short_test ⟨d.m,by omega⟩
    have hh := sum_le_sum hp
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul] at hh
    omega
  obtain ⟨F,hf,hline⟩ := supported h hn he hl hm
  have hc := curve_bound h ht ho hs hf hline (hb F hf.1 hline) hm
  let I := Ico 2 (d.m-2)
  have hi : I ⊆ range d.m := fun i hi => mem_range.mpr (by have := mem_Ico.mp hi; omega)
  have hi' : I.card = d.m-4 := by unfold I; rw [Nat.card_Ico]; omega
  have hj (i : ℕ) (hit : i ∈ range d.m) :
      weight S p (d.q i) + weight S p (d.r i) + 2 * value S p (d.q i) +
        (if i ∈ I then 48 else 0) ≤
      80 + (if i ∈ I then mix (value S (d.q i) p) (value S (d.r i) p) else 0) := by
    split
    next hI =>
      have := mem_Ico.mp hI
      have hx := column_eq (h.central i (mem_range.mp hit)) he
      have hu := column_score h ht (mem_range.mp hit)
      rw [full_score (by omega) (by omega) (by omega)] at hu
      omega
    simpa using hp i hit
  have hh := sum_le_sum hj
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib (f := fun _ => 80),← sum_filter,
    ← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hi,sum_const,sum_const,hi',card_range,
    smul_eq_mul,smul_eq_mul] at hh
  unfold I at hh
  omega

variable (c : ArrangementRuns S)

lemma holes (hp : p ∈ S) :
    (∑ x ∈ c.system.holes p, weight S p x) + 24 * defectDegree S p ≤
      (c.system.holes p).card * 52 := by
  have one (x : Point) (_ : x ∈ c.system.holes p) :
      weight S p x + (if x ∈ defectNeighbors S p then 24 else 0) ≤ 52 := by
    split
    next h =>
      have hd := (mem_defectNeighbors hp).mp h
      rw [weight,transfer_zero (defectPairs_symm hd)]
      split <;> omega
    exact weight_le S p x
  have hb := sum_le_sum one
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (c.mandatory hp),
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_comm _ 24] at hb
  exact hb

lemma account (hp : p ∈ S)
    (hd : ∀ d ∈ c.runs p, ∑ x ∈ d.partners, weight S p x ≤ 2120) :
    8 * (∑ x ∈ S.erase p, (weight S p x : ℤ)) + 1896*(defectDegree S p : ℤ) ≤
      2120 * (c.system.pivot p).charge := by
  have hc : (∑ x ∈ c.system.covered p, weight S p x) ≤ (c.runs p).length*2120 :=
    run_sum_bound _ _ _ hd
  have hsub : c.system.covered p ⊆ S.erase p := by
    intro x hx
    obtain ⟨T,ht,hx⟩ := System.exists_strip hx
    exact c.system.partners p hp T ht hx
  have hs : (∑ x ∈ c.system.holes p, weight S p x) +
      (∑ x ∈ c.system.covered p, weight S p x) = ∑ x ∈ S.erase p, weight S p x :=
    sum_sdiff hsub
  have h₁ := holes c hp
  have h₂ : defectDegree S p ≤ (c.system.holes p).card := card_le_card (c.mandatory hp)
  have hi : 8 * (∑ x ∈ S.erase p, weight S p x) + 1896*defectDegree S p ≤
      2120 * (8*(c.runs p).length + (c.system.holes p).card) := by omega
  rw [Pivot.charge,System.holes_card,System.count]
  simp only [ArrangementRuns.system,List.length_map] at *
  exact_mod_cast hi

theorem reverse (hs : Spans S) (hn : 2 ≤ S.card) (hw : c.Witnessed)
    (hl : maxLine S ≤ 37)
    (hb : ∀ F : Form ℝ, F.full → F.noLine → (smoothSet S F).card ≤ 101) :
    224 * ((S.card:ℤ) - (highPoints S).card) * ((S.card:ℤ) - 1) +
      3792 * (defects S:ℤ) ≤ 2120 * total c.system.pivots Pivot.charge := by
  have h : 8 * (((S.card:ℤ) - (highPoints S).card) * (((S.card:ℤ)-1)*28)) +
      1896 * (2*(defects S:ℤ)) ≤ 2120 * total c.system.pivots Pivot.charge := by
    apply c.reverse_bill (fun p x => weight S p x) (fun p x => transfer S p x)
    · intro p hp x hx
      unfold weight
      split_ifs <;> omega
    · intro p hp
      apply account c hp
      intro d hd
      obtain ⟨ho,ht⟩ := hw p hp d hd
      have hv := c.valid p hp d hd
      by_cases he : p ∈ highPoints S
      · exact high_bound hv ht he
      exact clean_bound hv ht ho hs hn he hl hb
  linarith only [h]

end Orchard.Depth
