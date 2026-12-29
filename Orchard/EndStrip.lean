module

public import Orchard.EndGeometry
public import Orchard.EndTable

/-!
# Counting both ends on a shared cubic

The excluded last column is represented by the first column of the
reversed strip. This gives the same score, with no loss in the sum.
-/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
open KyOrchard KyOrchard.RealRows
open KyOrchard.Dual (Spans)
open KyOrchardPlane (Form)
open KyOrchard.ProjectiveCubic (Curve Pt affinePoint asGroup group_model medial star label)

namespace Orchard.Edge
open Orchard.Depth (Ray Hit Contact contact clear_rays gap_three cycle left right)

variable {S : Finset Point} {p x : Point} {d : Run} {F : Form ℝ}
  {G : Type*} [AddCommGroup G] {κ : G} {g : Point → G}


structure Column (S : Finset Point) (p x : Point) (d : Run) (i : ℕ) : Prop where
  valid : d.Valid S p
  traced : d.Traced S p
  bound : i+1 < d.m
  partner : d.q i = x

lemma Column.regular {i : ℕ} (h : Column S p x d i) : Regular S p x (d.r i) := by
  rw [← h.partner]
  exact h.valid.central i (by have := h.bound; omega)

def scores (S : Finset Point) (p x : Point) : Finset ℕ :=
  (range 4).filter fun v => ∃ e i, Column S p x e i ∧ v = score i (e.m-1-i)

def value (S : Finset Point) (p x : Point) : ℕ := (scores S p x).sup id

lemma value_le (S : Finset Point) (p x : Point) : value S p x ≤ 3 := by
  apply Finset.sup_le
  intro n hn
  exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hn).1)

lemma witness (h : value S p x ≠ 0) :
    ∃ e i, Column S p x e i ∧ value S p x = score i (e.m-1-i) := by
  have hn : (scores S p x).Nonempty := by
    by_contra he
    exact h (by rw [value,not_nonempty_iff_eq_empty.mp he,sup_empty]; rfl)
  obtain ⟨v,hv,he⟩ := exists_mem_eq_sup (scores S p x) hn id
  unfold value
  rw [he]
  exact (mem_filter.mp hv).2

lemma defect_zero (h : (p,x) ∈ defectPairs S) : value S p x = 0 := by
  by_contra he
  obtain ⟨_,_,hi,_⟩ := witness he
  exact (mem_defectPairs.mp h).2.2.2 hi.regular.card

lemma column_score (h : d.Valid S p) (ht : d.Traced S p) {i : ℕ} (hi : i < d.m) :
    score i (d.m-1-i) ≤ value S p (d.q i) := by
  apply le_sup (f := id) (b := score i (d.m-1-i))
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (score_le _ _)),?_⟩
  by_cases he : i+1 < d.m
  · exact ⟨d,i,⟨h,ht,he,rfl⟩,rfl⟩
  have := h.five
  refine ⟨rev d,0,⟨valid_rev h,traced_rev ht,by change 1 < d.m; omega,?_⟩,?_⟩
  · simp only [rev,Nat.sub_zero,show d.m-1=i by omega]
  simp only [rev,Nat.sub_zero,show d.m-1=i by omega,Nat.sub_self]
  exact score_comm i 0

lemma score_sum (h : d.Valid S p) (ht : d.Traced S p) :
    outgoing d.m ≤ ∑ x ∈ d.partners, value S p x := by
  rw [h.sum_partners,outgoing,← Clip.sum_range]
  exact sum_le_sum fun i hi => Nat.add_le_add
    (column_score h ht (mem_range.mp hi)) (column_score h.flip ht.flip (mem_range.mp hi))

/-- On a shared support, the two extents can be oriented by the step
of the first strip. A missing witness contributes zero. -/
lemma extents (h : Labelled S (smoothSet S F) κ g p d) (ht : d.Traced S p)
    (hs : Spans S) (hf : Supports p d.partners F) (hl : F.noLine)
    {k l : ℕ} (hk : Gap d (smoothSet S F) p g k) (hb : Gap d.flip (smoothSet S F) p g l)
    {i : ℕ} (hi : 3 ≤ i) (hj : i+3 < d.m) :
    ∃ a b, Ray ((smoothSet S F).image g) (g p) (g (d.q i)) (g (d.r i)) (d.delta p g) a ∧
      Ray ((smoothSet S F).image g) (g p) (g (d.q i)) (g (d.r i)) (-d.delta p g) b ∧
      (¬ ((k = 2 ∧ d.m-1-i = 3) ∨ (l = 2 ∧ i = 3)) → value S (d.q i) p ≤ score a b) := by
  have hk₂ := h.gap_two hk
  have hl₂ := h.flip.gap_two hb
  by_cases blocked : (k = 2 ∧ d.m-1-i = 3) ∨ (l = 2 ∧ i = 3)
  · obtain ⟨a,b,ha,hb',_⟩ := (h.zero_width (i := i) (by omega)).extent
    exact ⟨0,0,Ray.empty ha (mem_image_of_mem _ (h.second (by omega))),
      Ray.empty hb' (mem_image_of_mem _ (h.second (by omega))),fun h' => (h' blocked).elim⟩
  by_cases hz : value S (d.q i) p = 0
  · obtain ⟨a,b,ha,hb,_⟩ := (h.zero_width (i := i) (by omega)).extent
    exact ⟨0,0,Ray.empty ha (mem_image_of_mem _ (h.second (by omega))),
      Ray.empty hb (mem_image_of_mem _ (h.second (by omega))),by omega⟩
  obtain ⟨e,j,he,hv⟩ := witness hz
  have hd : Interior S p (d.q i) d (i-1) :=
    ⟨h.valid,ht,by omega,congrArg d.q (by omega)⟩
  have inside : e.region (d.q i) ⊆ smoothSet S F ∧
      (e.delta (d.q i) g = d.delta p g ∨ e.delta (d.q i) g = -d.delta p g) := by
    cases j with
    | zero =>
      apply endpoint h ht hs hf.1 hl hi hj _ _ he.valid he.traced he.partner
      · intro hlast
        exact (mem_sdiff.mp (hk.inside 2 (by omega))).2
      intro hfirst
      have he' := hb.inside 2 (by omega)
      rw [Run.flip_unused] at he'
      exact (mem_sdiff.mp he').2
    | succ j =>
      have hh : Interior S (d.q i) p e j := ⟨he.valid,he.traced,he.bound,he.partner⟩
      exact ⟨hd.transverse_inside hs hh hf hl (.inl ⟨by omega,by omega⟩),
        h.transverse_step hs hd hh⟩
  have rev' : Labelled S (smoothSet S F) κ g (d.q i) e := ⟨he.valid,h.model,inside.1⟩
  have hb := he.bound
  obtain ⟨h₁,h₂⟩ := clear_rays rev' (i := j) (by omega)
  have hr := hd.regular.unique he.regular.swap
  rw [show i-1+1 = i by omega] at hr
  rw [he.partner,← hr] at h₁ h₂
  rcases inside.2 with hδ | hδ
  · rw [hδ] at h₁ h₂
    exact ⟨_,_,h₁,h₂,fun _ => (hv.trans (score_comm _ _)).le⟩
  rw [hδ] at h₁ h₂
  rw [neg_neg] at h₂
  exact ⟨_,_,h₂,h₁,fun _ => hv.le⟩

lemma arm_bound {W : Finset Point} (h : Labelled S W κ g p d)
    {i j k l k' l' a b s : ℕ} {x y : Clip.Entry} (hij : i+j+1 = d.m)
    (hk : Gap d W p g k) (hl : Gap d.flip W p g l)
    (hx : Hit p d g x k) (hy : Hit p d.flip g y l)
    (ha : Ray (W.image g) (g p) (g (d.q i)) (g (d.r i)) (d.delta p g) a)
    (hb : Ray (W.image g) (g p) (g (d.q i)) (g (d.r i)) (-d.delta p g) b)
    (hc : a ≤ left x k' i j) (hd : b ≤ right y l' i j)
    (he : 44 ≤ d.m → d.m+s ≤ 50 → 2*d.m+k+l+s = 102)
    (hu : W.card ≤ 101) :
    score a b ≤ arm x y k' l' i j s := by
  cases x <;> cases y <;> simp only [arm] <;> try exact score_mono hc hd
  split
  next hh =>
    have ht := he (by omega) (by omega)
    have hcy := cycle h hk hl hx hy
    have hr (t : ℕ) (htt : t < d.m) :
        g (d.r 0) - t • d.delta p g ∈ W.image g := by
      rw [← h.second_translate (i := 0) (t := t) (by omega),zero_add]
      exact mem_image_of_mem _ (h.second htt)
    have ht' := h.second_translate (i := 0) (t := i) (by omega)
    rw [zero_add] at ht'
    obtain ⟨h₁,h₂⟩ := hcy.limits (i := i) (m := d.m) (s := s) (a := a) (b := b)
      (by omega) (by rw [h.model.card_labels]; omega) (by omega) hr
      (by rw [← ht']; exact ha.2.2) (by rw [← ht']; exact hb.2.2)
    exact score_mono (le_min hc (by omega)) (le_min hd h₂)
  exact score_mono hc hd

lemma both_returns (h : Labelled S (smoothSet S F) κ g p d) (ht : d.Traced S p)
    (hs : Spans S) (hf : Supports p d.partners F) (hl : F.noLine)
    {k l l' s : ℕ} {u v : Clip.Entry}
    (hg : Gap d (smoothSet S F) p g k) (hg' : Gap d.flip (smoothSet S F) p g l)
    (hx : Hit p d g u k) (hy : Hit p d.flip g v l)
    (hk : Contact (smoothSet S F) p d g u k) (hb : Contact (smoothSet S F) p d.flip g v l)
    (he : 44 ≤ d.m → d.m+s ≤ 50 → 2*d.m+k+l+s = 102)
    (hl₃ : 3 ≤ l) (hll : l ≤ l') (hu : (smoothSet S F).card ≤ 101)
    {i : ℕ} (hi : 3 ≤ i) (hj : i+3 < d.m) :
    mix (value S (d.q i) p) (value S (d.r i) p) ≤ pair u v k l' i (d.m-1-i) s := by
  obtain ⟨a,b,ha,hb',hq⟩ := extents h ht hs hf hl hg hg' hi hj
  have hf' : Supports p d.flip.partners F := by rwa [Run.partners_flip]
  obtain ⟨e,f,h₁,h₂,hr⟩ := extents h.flip ht.flip hs hf' hl hg' hg hi hj
  have hsum : i+(d.m-1-i)+1 = d.m := by omega
  have h₁' := h₁
  have h₂' := h₂
  rw [h.flip_delta,neg_neg] at h₂'
  rw [h.flip_delta] at h₁'
  obtain ⟨ha',hf''⟩ := hk hsum ha h₂' k (le_refl k)
  have hb'' := hb'
  rw [← h.flip_delta] at h₁' hb''
  obtain ⟨he',hb₀⟩ := hb hsum h₁' hb'' l' hll
  have hq' : value S (d.q i) p ≤ cap u v k l' i (d.m-1-i) s := by
    unfold cap
    split
    · exact value_le _ _ _
    exact (hq (by omega)).trans (arm_bound h hsum hg hg' hx hy ha hb' ha' hb₀ he hu)
  have hr' : value S (d.r i) p ≤ cap v u l' k i (d.m-1-i) s := by
    unfold cap
    split
    · exact value_le _ _ _
    exact (hr (by change ¬ ((l = 2 ∧ d.m-1-i = 3) ∨ (k = 2 ∧ i = 3)); omega)).trans
      (arm_bound h.flip hsum hg' hg hy hx h₁ h₂ he' hf''
        (s := s) (by change 44 ≤ d.m → _; intro hm hs'; have := he hm hs'; change 2*d.m+l+k+s = 102; omega) hu)
  unfold pair mix
  exact Nat.add_le_add (Nat.add_le_add hq' hr') (Nat.mul_le_mul_left _ (max_le_max hq' hr'))

lemma returns (h : Labelled S (smoothSet S F) κ g p d) (ht : d.Traced S p)
    (ho : d.OneSided S) (hs : Spans S) (hf : Supports p d.partners F) (hl : F.noLine)
    (ha : (smoothSet S F).card ≤ 101) (hm : 37 ≤ d.m) (hu : d.m ≤ 48) :
    18*d.m + (∑ i ∈ Ico 3 (d.m-3), mix (value S (d.q i) p) (value S (d.r i) p)) ≤
      436 + outgoing d.m + 12*(d.m-6) := by
  have hsize := h.unused_card
  have hc : (d.unused (smoothSet S F) g).card < d.m := by omega
  obtain ⟨k,_,hk⟩ := h.gap_exists hc
  obtain ⟨l,_,hl'⟩ := h.flip.gap_exists (by rwa [Run.flip_unused])
  obtain ⟨u,hx,hx'⟩ := contact h hk
  obtain ⟨v,hy,hy'⟩ := contact h.flip hl'
  have := h.gap_two hk
  have := gap_three h ho hf hl hl'
  have hkl := h.gap_sum hc hk hl'
  let s := if d.m < 44 then 0 else min 7 (102-2*d.m-k-l)
  have hs₀ : s ≤ 7 := by unfold s; split <;> omega
  have hs₁ : d.m < 44 → s = 0 := by intro h; exact ite_eq_left h
  have hs₂ : 2*d.m+k+l+s ≤ 102 := by unfold s; split <;> omega
  have hs₃ : 44 ≤ d.m → d.m+s ≤ 50 → 2*d.m+k+l+s = 102 := by unfold s; split <;> omega
  have test := long_test u v hm hu (h.gap_two hk) hs₀ hs₁ (by omega)
  refine le_trans (Nat.add_le_add_left ?_ _) test
  rw [incoming,← Clip.trimmed d.m 3 (fun i => pair u v k (102-2*d.m-k-s) i (d.m-1-i) s)]
  apply sum_le_sum
  intro i hi
  rw [mem_Ico] at hi
  exact both_returns h ht hs hf hl hk hl' hx hy hx' hy' hs₃ (by omega) (by omega) ha hi.1 (by omega)

/-- The table applies to the actual real cubic supporting the run. -/
theorem curve_bound (h : d.Valid S p) (ht : d.Traced S p) (ho : d.OneSided S)
    (hs : Spans S) (hf : Supports p d.partners F) (hl : F.noLine)
    (ha : (smoothSet S F).card ≤ 101) (hm : 37 ≤ d.m) :
    18*d.m + (∑ i ∈ Ico 3 (d.m-3), mix (value S (d.q i) p) (value S (d.r i) p)) ≤
      436 + outgoing d.m + 12*(d.m-6) := by
  have hlen := (h.four_smooth_rows ho hf hl).trans ha
  rw [h.card] at hlen
  let C : Curve := ⟨F,hf.1,hl⟩
  have hsub := h.row_smooth hf hl
  have hp := (mem_smoothSet.mp (hsub (mem_union_right _ (show p ∈ d.rows p by
    simp [Run.rows])))).2
  let origin : Pt C := affinePoint C p hp.1 hp.2
  let _ := asGroup origin (medial C)
  have labels : Labelled S (smoothSet S F) (star origin origin) (label origin) p d :=
    ⟨h,group_model origin (medial C) S,hsub⟩
  exact returns labels ht ho hs hf hl ha hm (by omega)

end Orchard.Edge
