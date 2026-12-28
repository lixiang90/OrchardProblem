module

public import Orchard.DepthTable
public import Orchard.DepthOrbit
public import KyOrchard.ReverseUpper

/-!
# Two distances at a reciprocal crossing

The forward strip needs only one column on each side for a positive score.
For the return bound we keep two columns on each side of the original strip.
This is enough to transfer the opposite strip to the same cubic. We keep
both extents of that strip, including their common choice of orientation.
-/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
open KyOrchard KyOrchard.RealRows
open KyOrchard.Dual (Spans)
open KyOrchardPlane (Form)
open KyOrchard.ProjectiveCubic (Curve Pt affinePoint asGroup group_model medial star label)

namespace Orchard.Depth

variable {S : Finset Point} {p x : Point} {d : Run} {F : Form ℝ}
  {G : Type*} [AddCommGroup G] {κ : G} {g : Point → G}

/-- Take the largest score of any witnessed interior column, including
both orientations. The same function is used on both sides of the sum. -/
def scores (S : Finset Point) (p x : Point) : Finset ℕ :=
  (range 13).filter fun v => ∃ e i, Interior S p x e i ∧ v = score (i+1) (e.m-1-(i+1))

def value (S : Finset Point) (p x : Point) : ℕ := (scores S p x).sup id

lemma value_le (S : Finset Point) (p x : Point) : value S p x ≤ 12 := by
  apply Finset.sup_le
  intro n hn
  exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hn).1)

lemma witness (h : value S p x ≠ 0) :
    ∃ e i, Interior S p x e i ∧ value S p x = score (i+1) (e.m-1-(i+1)) := by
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
  by_cases he : i = 0 ∨ d.m-1-i = 0
  · rcases he with he|he <;> simp [he]
  have ha : i-1+1 = i := by omega
  apply le_sup (f := id) (b := score i (d.m-1-i))
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (score_le _ _)),
    d,i-1,⟨h,ht,by omega,congrArg d.q ha⟩,by rw [ha]⟩

lemma score_sum (h : d.Valid S p) (ht : d.Traced S p) :
    outgoing d.m ≤ ∑ x ∈ d.partners, value S p x := by
  rw [h.sum_partners,outgoing,← Clip.sum_range]
  exact sum_le_sum fun i hi => Nat.add_le_add
    (column_score h ht (mem_range.mp hi)) (column_score h.flip ht.flip (mem_range.mp hi))

/-- Besides the opposite pivot, the label one step before it is unavailable.
It is the label of one of the two additional rows of the opposite strip. -/
def Ray (X : Finset G) (P Q R δ : G) (n : ℕ) : Prop :=
  Reach X P Q R δ n ∧ (n = 0 ∨ P + n • δ ≠ Q - δ) ∧
    ∀ t ≤ n, R - t • δ ∈ X

lemma Ray.empty {X : Finset G} {P Q R δ : G} {n : ℕ} (h : Reach X P Q R δ n) (hr : R ∈ X) :
    Ray X P Q R δ 0 :=
  ⟨⟨fun t ht => h.inside t (by omega),fun t ht => h.avoids t (by omega),
    fun t ht j hj => h.disjoint t (by omega) j (by omega)⟩,.inl rfl,fun t ht => by simpa [show t=0 by omega] using hr⟩

lemma Ray.stop {X : Finset G} {P Q R δ : G} {n t : ℕ} (h : Ray X P Q R δ n)
    (ht : 2 ≤ t) (he : P + t • δ = Q) : n + 2 ≤ t := by
  have := h.1.before he
  rcases h.2.1 with h₀|hg
  · omega
  by_contra! hh
  rw [show t = n+1 by omega,succ_nsmul,← add_assoc] at he
  exact hg (eq_sub_iff_add_eq.mpr he)

lemma clear_rays {W : Finset Point} (h : Labelled S W κ g p d) {i : ℕ} (hi : i < d.m) :
    Ray (W.image g) (g (d.q i)) (g p) (g (d.r i)) (d.delta p g) (d.m-1-i) ∧
    Ray (W.image g) (g (d.q i)) (g p) (g (d.r i)) (-d.delta p g) i := by
  have hlast : d.m-1 < d.m := by omega
  constructor
  · refine ⟨h.positive hi,.inr ?_,?_⟩
    rotate_left
    · intro t ht
      rw [← h.second_translate (i := i) (t := t) (by omega)]
      exact mem_image_of_mem _ (h.second (by omega))
    have ht := h.first_translate (i := i) (t := d.m-1-i) (by omega)
    rw [show i+(d.m-1-i) = d.m-1 by omega] at ht
    have he : g p - d.delta p g = g d.u := by rw [Run.delta]; abel
    rw [← ht,he]
    intro hx
    exact (h.valid.row_separation hlast).1
      ((h.model.inj (h.first hlast) h.up hx).symm ▸ (by simp [Run.rows] : d.u ∈ d.rows p))
  · refine ⟨h.negative hi,.inr ?_,?_⟩
    rotate_left
    · intro t ht
      have he := h.second_translate (i := i-t) (t := t) (by omega)
      rw [Nat.sub_add_cancel ht] at he
      rw [he,smul_neg,sub_neg_eq_add,sub_add_cancel]
      exact mem_image_of_mem _ (h.second (by omega))
    have ht := h.first_translate (i := 0) (t := i) (by omega)
    rw [zero_add] at ht
    have he : g p - -d.delta p g = g d.v := by
      rw [← h.flip_delta,Run.delta]
      change g p - (g p - g d.v) = g d.v
      abel
    rw [he,ht,smul_neg,add_neg_cancel_right]
    intro hx
    have h₀ : 0 < d.m := by omega
    exact (h.valid.row_separation h₀).1
      ((h.model.inj (h.first h₀) h.down hx).symm ▸ (by simp [Run.rows] : d.v ∈ d.rows p))

def Hit (p : Point) (d : Run) (g : Point → G) (u : Clip.Entry) (k : ℕ) : Prop :=
  match u with
  | .first => g p + k • d.delta p g = g (d.q 0)
  | .last => g p + k • d.delta p g = g (d.r (d.m-1))
  | .outside => True

def Contact (W : Finset Point) (p : Point) (d : Run) (g : Point → G) (u : Clip.Entry) (k : ℕ) :=
  ∀ ⦃i j⦄, i+j+1 = d.m → ∀ ⦃a b⦄,
    Ray (W.image g) (g p) (g (d.q i)) (g (d.r i)) (d.delta p g) a →
    Ray (W.image g) (g p) (g (d.r i)) (g (d.q i)) (d.delta p g) b →
    ∀ l, k ≤ l → a ≤ left u l i j ∧ b ≤ right u l i j

/-- A single kind of contact works for all columns in the given direction. -/
lemma contact {W : Finset Point} (h : Labelled S W κ g p d) {k : ℕ} (hk : Gap d W p g k) :
    ∃ u, Hit p d g u k ∧ Contact W p d g u k := by
  have := h.gap_two hk
  rcases h.gap_end hk with hm|hq|hr
  · refine ⟨.outside,trivial,?_⟩
    intro i j hij a b ha hb l hl
    have := ha.1.misses hm
    have := hb.1.misses hm
    simp only [left,right]
    omega
  · refine ⟨.first,hq,?_⟩
    intro i j hij a b ha hb l hl
    have he : g p + (k+i) • d.delta p g = g (d.q i) := by
      rw [add_smul,← add_assoc,hq]
      simpa using (h.first_translate (i := 0) (t := i) (by omega)).symm
    have := ha.stop (by omega) he
    have := hb.1.before_double he
    simp only [left,right]
    omega
  · refine ⟨.last,hr,?_⟩
    intro i j hij a b ha hb l hl
    have he : g p + (k+j) • d.delta p g = g (d.r i) := by
      rw [add_smul,← add_assoc,hr]
      have ht := h.second_translate (i := i) (t := j) (by omega)
      rw [show i+j = d.m-1 by omega] at ht
      exact eq_sub_iff_add_eq.mp ht
    have := hb.stop (by omega) he
    have := ha.1.before_double he
    simp only [left,right]
    omega

/-- On a shared support, the two extents can be oriented by the step
of the first strip. A missing witness contributes zero. -/
lemma extents (h : Labelled S (smoothSet S F) κ g p d) (ht : d.Traced S p)
    (hs : Spans S) (hf : Supports p d.partners F) (hl : F.noLine)
    {i : ℕ} (hi : 2 ≤ i) (hj : i+2 < d.m) :
    ∃ a b, Ray ((smoothSet S F).image g) (g p) (g (d.q i)) (g (d.r i)) (d.delta p g) a ∧
      Ray ((smoothSet S F).image g) (g p) (g (d.q i)) (g (d.r i)) (-d.delta p g) b ∧
      value S (d.q i) p ≤ score a b := by
  by_cases hz : value S (d.q i) p = 0
  · obtain ⟨a,b,ha,hb,_⟩ := (h.zero_width (i := i) (by omega)).extent
    exact ⟨0,0,Ray.empty ha (mem_image_of_mem _ (h.second (by omega))),
      Ray.empty hb (mem_image_of_mem _ (h.second (by omega))),by omega⟩
  obtain ⟨e,j,he,hv⟩ := witness hz
  have hd : Interior S p (d.q i) d (i-1) :=
    ⟨h.valid,ht,by omega,congrArg d.q (by omega)⟩
  have hx := hd.transverse_inside hs he hf hl (.inl ⟨by omega,by omega⟩)
  have rev : Labelled S (smoothSet S F) κ g (d.q i) e := ⟨he.valid,h.model,hx⟩
  have hb := he.bound
  obtain ⟨h₁,h₂⟩ := clear_rays rev (i := j+1) (by omega)
  have hr := hd.regular.unique he.regular.swap
  rw [show i-1+1 = i by omega] at hr
  rw [he.partner,← hr] at h₁ h₂
  rcases h.transverse_step hs hd he with hδ | hδ
  · rw [hδ] at h₁ h₂
    exact ⟨_,_,h₁,h₂,(hv.trans (score_comm _ _)).le⟩
  rw [hδ] at h₁ h₂
  rw [neg_neg] at h₂
  exact ⟨_,_,h₂,h₁,hv.le⟩

lemma arm_bound {W : Finset Point} (h : Labelled S W κ g p d)
    {i j k l k' l' a b s : ℕ} {x y : Clip.Entry} (hij : i+j+1 = d.m)
    (hk : Gap d W p g k) (hl : Gap d.flip W p g l)
    (hx : Hit p d g x k) (hy : Hit p d.flip g y l)
    (ha : Ray (W.image g) (g p) (g (d.q i)) (g (d.r i)) (d.delta p g) a)
    (hb : Ray (W.image g) (g p) (g (d.q i)) (g (d.r i)) (-d.delta p g) b)
    (hc : a ≤ left x k' i j) (hd : b ≤ right y l' i j)
    (he : 45 ≤ d.m → s ≤ 3 → 2*d.m+k+l+s = 102)
    (hkl : 5 ≤ k+l) (hu : W.card ≤ 101) :
    score a b ≤ arm x y k' l' i j s := by
  cases x <;> cases y <;> simp only [arm] <;> try exact score_mono hc hd
  split
  next hh =>
    have ht := he (by omega) hh.2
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
    (he : 45 ≤ d.m → s ≤ 3 → 2*d.m+k+l+s = 102) (hkl : 5 ≤ k+l)
    (hll : l ≤ l') (hu : (smoothSet S F).card ≤ 101)
    {i : ℕ} (hi : 2 ≤ i) (hj : i+2 < d.m) :
    mix (value S (d.q i) p) (value S (d.r i) p) ≤ pair u v k l' i (d.m-1-i) s := by
  obtain ⟨a,b,ha,hb',hq⟩ := extents h ht hs hf hl hi hj
  have hf' : Supports p d.flip.partners F := by rwa [Run.partners_flip]
  obtain ⟨e,f,h₁,h₂,hr⟩ := extents h.flip ht.flip hs hf' hl hi hj
  have hsum : i+(d.m-1-i)+1 = d.m := by omega
  have h₁' := h₁
  have h₂' := h₂
  rw [h.flip_delta,neg_neg] at h₂'
  rw [h.flip_delta] at h₁'
  obtain ⟨ha',hf''⟩ := hk hsum ha h₂' k (le_refl k)
  have hb'' := hb'
  rw [← h.flip_delta] at h₁' hb''
  obtain ⟨he',hb₀⟩ := hb hsum h₁' hb'' l' hll
  have hq' := hq.trans (arm_bound h hsum hg hg' hx hy ha hb' ha' hb₀ he hkl hu)
  have hr' := hr.trans (arm_bound h.flip hsum hg' hg hy hx h₁ h₂ he' hf''
    (s := s) (by change 45 ≤ d.m → _; intro hm hs'; have := he hm hs'; change 2*d.m+l+k+s = 102; omega) (by omega) hu)
  unfold pair mix
  exact Nat.add_le_add (Nat.add_le_add hq' hr') (Nat.mul_le_mul_left _ (max_le_max hq' hr'))

lemma returns (h : Labelled S (smoothSet S F) κ g p d) (ht : d.Traced S p)
    (ho : d.OneSided S) (hs : Spans S) (hf : Supports p d.partners F) (hl : F.noLine)
    (ha : (smoothSet S F).card ≤ 101) (hm : 38 ≤ d.m) (hu : d.m ≤ 48) :
    80*d.m + (∑ i ∈ Ico 2 (d.m-2), mix (value S (d.q i) p) (value S (d.r i) p)) ≤
      2120 + outgoing d.m + 48*(d.m-4) := by
  have hsize := h.unused_card
  have hc : (d.unused (smoothSet S F) g).card < d.m := by omega
  obtain ⟨k,_,hk⟩ := h.gap_exists hc
  obtain ⟨l,_,hl'⟩ := h.flip.gap_exists (by rwa [Run.flip_unused])
  obtain ⟨u,hx,hx'⟩ := contact h hk
  obtain ⟨v,hy,hy'⟩ := contact h.flip hl'
  have := h.gap_two hk
  have := gap_three h ho hf hl hl'
  have hkl := h.gap_sum hc hk hl'
  let s := if d.m < 45 then 0 else min 4 (102-2*d.m-k-l)
  have hs₀ : s ≤ 4 := by unfold s; split <;> omega
  have hs₁ : d.m < 45 → s = 0 := by intro h; exact ite_eq_left h
  have hs₂ : 2*d.m+k+l+s ≤ 102 := by unfold s; split <;> omega
  have hs₃ : 45 ≤ d.m → s ≤ 3 → 2*d.m+k+l+s = 102 := by unfold s; split <;> omega
  have test := long_test u v hm hu (h.gap_two hk) hs₀ hs₁ (by omega)
  refine le_trans (Nat.add_le_add_left ?_ _) test
  rw [incoming,← Clip.trimmed d.m 2 (fun i => pair u v k (102-2*d.m-k-s) i (d.m-1-i) s)]
  apply sum_le_sum
  intro i hi
  rw [mem_Ico] at hi
  exact both_returns h ht hs hf hl hk hl' hx hy hx' hy' hs₃ (by omega) (by omega) ha hi.1 (by omega)

/-- The table applies to the actual real cubic supporting the run. -/
theorem curve_bound (h : d.Valid S p) (ht : d.Traced S p) (ho : d.OneSided S)
    (hs : Spans S) (hf : Supports p d.partners F) (hl : F.noLine)
    (ha : (smoothSet S F).card ≤ 101) (hm : 38 ≤ d.m) :
    80*d.m + (∑ i ∈ Ico 2 (d.m-2), mix (value S (d.q i) p) (value S (d.r i) p)) ≤
      2120 + outgoing d.m + 48*(d.m-4) := by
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

end Orchard.Depth
