module

public import KyOrchard.ClipLocal
public import KyOrchard.OneSided

/-!
# Two contacts with the same string

The string and the two gaps fill an entire orbit. The opposite string is
in a disjoint orbit. Extending that string by even a few steps therefore
uses new smooth points unless it already completes its own orbit.
-/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
open KyOrchard KyOrchard.RealRows

namespace Orchard.Depth

variable {G : Type*} [AddCommGroup G] {X : Finset G} {Q R δ : G} {L : ℕ}

structure Cycle (X : Finset G) (Q R δ : G) (L : ℕ) : Prop where
  period : L • δ = 0
  early : ∀ t < L, t • δ = 0 → t = 0
  inside : ∀ t < L, Q + t • δ ∈ X
  away : ∀ t < L, Q + t • δ ≠ R

private lemma sub_steps (δ : G) {a b : ℕ} (h : b ≤ a) :
    (a-b) • δ = a • δ - b • δ := by
  rw [eq_sub_iff_add_eq,← add_smul,Nat.sub_add_cancel h]

lemma Cycle.inj (h : Cycle X Q R δ L) {i j : ℕ} (hi : i < L) (hj : j < L)
    (he : i • δ = j • δ) : i = j := by
  have aux {a b : ℕ} (ha : a < L) (hb : b ≤ a) (hs : a • δ = b • δ) : a = b := by
    have := h.early (a-b) (by omega) (by rw [sub_steps _ hb,hs,sub_self])
    omega
  rcases le_total i j with hl|hl
  · exact (aux hj hl he.symm).symm
  exact aux hi hl he

/-- Consecutive points of a second orbit, starting anywhere, are extra. -/
lemma Cycle.reserve (h : Cycle X Q R δ L) {B : G} {m : ℕ} (hm : m ≤ L)
    (hs : ∀ i < m, B + i • δ ∈ X) {r : ℕ} (hr : B + r • δ = R) :
    L + m ≤ X.card := by
  let A := (range L).image fun i => Q + i • δ
  let T := (range m).image fun i => B + i • δ
  have ca : A.card = L := by
    unfold A
    rw [card_image_of_injOn,card_range]
    intro i hi j hj he
    exact h.inj (mem_range.mp hi) (mem_range.mp hj) (add_left_cancel he)
  have ct : T.card = m := by
    unfold T
    rw [card_image_of_injOn,card_range]
    intro i hi j hj he
    exact h.inj ((mem_range.mp hi).trans_le hm) ((mem_range.mp hj).trans_le hm)
      (add_left_cancel he)
  have ha {x : G} (hx : x ∈ A) : x + δ ∈ A ∧ x - δ ∈ A := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [mem_range] at hi
    constructor
    · by_cases hh : i+1 < L
      · exact mem_image.mpr ⟨i+1,mem_range.mpr hh,by rw [succ_nsmul,add_assoc]⟩
      exact mem_image.mpr ⟨0,mem_range.mpr (by omega),by
        rw [zero_smul,add_zero,add_assoc,← succ_nsmul,show i+1=L by omega,h.period,add_zero]⟩
    · by_cases hh : i = 0
      · refine mem_image.mpr ⟨L-1,mem_range.mpr (by omega),?_⟩
        rw [hh,zero_smul,add_zero,eq_sub_iff_add_eq,add_assoc,← succ_nsmul,
          Nat.sub_add_cancel (show 1 ≤ L by omega),h.period,add_zero]
      refine mem_image.mpr ⟨i-1,mem_range.mpr (by omega),?_⟩
      rw [eq_sub_iff_add_eq,add_assoc,← succ_nsmul,Nat.sub_add_cancel (by omega)]
  have hd : Disjoint A T := by
    apply disjoint_left.mpr
    intro y hy ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    have step (a b : ℕ) (hb : B + a • δ ∈ A) : B + b • δ ∈ A := by
      induction b with
      | zero =>
        induction a with
        | zero => exact hb
        | succ a ih =>
          apply ih
          simpa only [succ_nsmul,← add_assoc,add_sub_cancel_right] using (ha hb).2
      | succ b ih => simpa only [succ_nsmul,← add_assoc] using (ha ih).1
    have hh := step i r hy
    rw [hr] at hh
    obtain ⟨t,ht,he⟩ := mem_image.mp hh
    exact h.away t (mem_range.mp ht) he
  have hsub : A ∪ T ⊆ X := by
    apply union_subset
    · intro x hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      exact h.inside _ (mem_range.mp ht)
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact hs _ (mem_range.mp ht)
  simpa only [card_union_of_disjoint hd,ca,ct] using card_le_card hsub

variable {S W : Finset Point} {p : Point} {d : Run} {κ : G} {g : Point → G}
  {k l i : ℕ}

/-- A first contact forward and a last contact on the flipped run both
belong to q. The gap labels supply the rest of its period. -/
lemma cycle (h : Labelled S W κ g p d) (hk : Gap d W p g k) (hl : Gap d.flip W p g l)
    (hx : g p + k • d.delta p g = g (d.q 0))
    (hy : g p + l • d.flip.delta p g = g (d.q (d.m-1))) :
    Cycle (W.image g) (g (d.q 0)) (g (d.r 0)) (d.delta p g) (d.m-1+l+k) := by
  have hm := h.valid.five
  have h₁ := hk.positive
  have h₂ := hl.positive
  have hf (t : ℕ) (ht : t < d.m) :
      g (d.q 0) + t • d.delta p g = g (d.q t) := by
    simpa using (h.first_translate (i := 0) (t := t) (by omega)).symm
  rw [h.flip_delta,smul_neg] at hy
  have hu : g (d.q 0) + (d.m-1+l) • d.delta p g = g p := by
    rw [add_smul,← add_assoc,hf _ (by omega),← hy,add_assoc,neg_add_cancel,add_zero]
  have gap (t : ℕ) (ht : d.m ≤ t) (hl' : t < d.m-1+l+k) :
      g (d.q 0) + t • d.delta p g ∈ d.unused W g := by
    by_cases ht' : d.m-1+l ≤ t
    · have he := hk.inside (t-(d.m-1+l)) (by omega)
      rw [← hu,add_assoc,← add_smul,Nat.add_sub_of_le ht'] at he
      exact he
    have he := hl.inside (d.m-1+l-t) (by omega)
    rw [Run.flip_unused,h.flip_delta,smul_neg,← hu,add_assoc,← sub_eq_add_neg,
      ← sub_steps _ (show d.m-1+l-t ≤ d.m-1+l by omega),
      show d.m-1+l-(d.m-1+l-t) = t by omega] at he
    exact he
  refine ⟨?_,?_,?_,?_⟩
  · apply add_left_cancel (a := g (d.q 0))
    rw [add_smul,← add_assoc,hu,hx,add_zero]
  · intro t ht he
    by_cases hm' : t < d.m
    · exact h.translate_inj hm' (by omega) (by simpa using he)
    have hm'' := (mem_sdiff.mp (gap t (by omega) ht)).2
    rw [he,add_zero] at hm''
    exact (hm'' (mem_image_of_mem _ (Run.q_mem (by omega)))).elim
  · intro t ht
    by_cases hm' : t < d.m
    · rw [hf _ hm']
      exact mem_image_of_mem _ (h.first hm')
    exact (mem_sdiff.mp (gap t (by omega) ht)).1
  · intro t ht
    by_cases hm' : t < d.m
    · rw [hf _ hm']
      exact h.first_second_ne hm' (by omega)
    intro he
    have hh := (mem_sdiff.mp (gap t (by omega) ht)).2
    rw [he] at hh
    exact hh (mem_image_of_mem _ (Run.r_mem (by omega)))

/-- The other string can use at most s additional points if s is smaller
than the number of positions absent from the second orbit. -/
lemma Cycle.limits {m a b s : ℕ} (h : Cycle X Q R δ L) (hi : i < m)
    (ht : X.card < L + (m+s+1)) (hle : m+s+1 ≤ L)
    (hr : ∀ t < m, R - t • δ ∈ X)
    (ha : ∀ t ≤ a, R - i • δ - t • δ ∈ X)
    (hb : ∀ t ≤ b, R - i • δ - t • (-δ) ∈ X) :
    a ≤ m-1-i+s ∧ b ≤ i+s := by
  constructor
  · by_contra! han
    apply ht.not_ge
    refine h.reserve hle (B := R - (m+s) • δ) ?_ (r := m+s) (by abel)
    intro t htm
    have he : R - (m+s) • δ + t • δ = R - (m+s-t) • δ := by
      have hx : (m+s) • δ = (m+s-t) • δ + t • δ := by
        rw [← add_smul,Nat.sub_add_cancel (by omega)]
      rw [hx]
      abel
    rw [he]
    by_cases hh : m+s-t < m
    · exact hr _ hh
    have hx := ha (m+s-t-i) (by omega)
    rwa [sub_sub,← add_smul,Nat.add_sub_of_le (show i ≤ m+s-t by omega)] at hx
  · by_contra! hbn
    apply ht.not_ge
    refine h.reserve hle (B := R - (m-1) • δ) ?_ (r := m-1) (by abel)
    intro t htm
    by_cases hh : t ≤ m-1
    · have hx : (m-1) • δ = (m-1-t) • δ + t • δ := by
        rw [← add_smul,Nat.sub_add_cancel hh]
      rw [hx,show R - ((m-1-t) • δ + t • δ) + t • δ = R - (m-1-t) • δ by abel]
      exact hr _ (by omega)
    have hx := hb (t-(m-1)+i) (by omega)
    rw [smul_neg,sub_neg_eq_add,add_smul] at hx
    have he : t • δ = (m-1) • δ + (t-(m-1)) • δ := by
      rw [← add_smul,Nat.add_sub_of_le (by omega)]
    rwa [he,show R - (m-1) • δ + ((m-1) • δ + (t-(m-1)) • δ) =
      R - i • δ + ((t-(m-1)) • δ + i • δ) by abel]

/-- The extra row is two steps behind the pivot and is not a partner. -/
lemma gap_three {F : KyOrchardPlane.Form ℝ} (h : Labelled S (smoothSet S F) κ g p d)
    (ho : d.OneSided S) (hf : Supports p d.partners F) (hn : F.noLine)
    (hl : Gap d.flip (smoothSet S F) p g l) : 3 ≤ l := by
  have hm := h.valid.five
  have ht := h.flip.gap_two hl
  by_contra! he
  obtain ⟨w,hw⟩ := ho
  have hu : Run.OuterAt S d.q d.r 0 w :=
    ⟨hw 0 (by omega),hw 1 (by omega),hw 2 (by omega)⟩
  obtain ⟨G,hg,_,_,hGw⟩ := h.valid.single_equation hu
  have hFw := hf.transfer hn (h.valid.path.subset.trans (erase_subset _ _)) h.valid.path.size hg hGw
  have hw' := hu.1.smooth_first hn hFw (hf.2.2 _ (Run.q_mem (by omega)))
    (hf.2.2 _ (Run.r_mem (by omega)))
  have hs := (hw 0 (by omega)).sum h.model hw' (h.first (by omega)) (h.second (by omega))
  have hc := (h.valid.central 0 (by omega)).sum h.model h.pivot (h.first (by omega))
    (h.second (by omega))
  change g w + g (d.q 2) + g (d.r 0) = κ at hs
  have h₂ := h.first_translate (i := 0) (t := 2) (by omega)
  rw [zero_add] at h₂
  have eq : g p + l • d.flip.delta p g = g w := by
    rw [show l=2 by omega,h.flip_delta,smul_neg]
    apply add_right_cancel (b := g (d.q 2) + g (d.r 0))
    rw [← add_assoc (g w),hs,← hc,h₂]
    abel
  apply hl.outside
  rw [Run.flip_unused,eq]
  refine mem_sdiff.mpr ⟨mem_image_of_mem _ hw',?_⟩
  intro hy
  obtain ⟨x,hx,heq⟩ := mem_image.mp hy
  have := h.model.inj (h.partners_sub hx) hw' heq
  exact h.valid.outer_separate hw (mem_union_left _ (this ▸ hx))

end Orchard.Depth
