module

public import Orchard.Flags

/-! Every live inner sector uses at least one outer position. Counting the
two sides separately also bounds ties. A matched sector gives three closed
flags. All constants include the ends of the affine diagram. -/
@[expose] public section
noncomputable section
namespace Orchard.Sweep
open Finset
open scoped Classical
variable {P : Finset Point} (W : Sweep P) {x : Flag}

def early := W.live.filter fun x => W.first x < W.second x
def late := W.live.filter fun x => W.second x < W.first x
def forward := W.outer.filter fun f => W.T f ∈ W.early
def backward := W.late.image W.T
def matched := W.forward ∩ W.backward
def closed := (germs P).filter W.system.Closed

lemma image_T {B : Finset Flag} (hb : ∀ x ∈ B, Flag.At P x) :
    (B.image W.T).card = B.card :=
  card_image_iff.mpr (fun x hx y hy h => Tinj (hb x hx) (hb y hy) h)

lemma early_card : W.live.card ≤ W.early.card + W.outer.card := by
  let A := W.live.filter fun x => ¬ W.first x < W.second x
  have hs : A.image W.T ⊆ W.outer := by
    intro f hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
    obtain ⟨h,lt⟩ := mem_filter.mp hx
    have he := mem_live.mp h
    exact mem_outer.mpr ⟨W.TAt he.1,(he.high (le_of_not_gt lt)).1⟩
  have ha : A.card ≤ W.outer.card := by
    rw [← W.image_T (B := A) (fun x h => (mem_live.mp (mem_filter.mp h).1).1)]
    exact card_le_card hs
  have hh : W.early.card + A.card = W.live.card :=
    card_filter_add_card_filter_not (s := W.live) (fun x => W.first x < W.second x)
  omega

lemma late_card : W.live.card ≤ W.late.card + W.outer.card := by
  let A := W.live.filter fun x => ¬ W.second x < W.first x
  have hs : A ⊆ W.outer.image W.T := by
    intro x hx
    obtain ⟨h,lt⟩ := mem_filter.mp hx
    have he := mem_live.mp h
    exact mem_image.mpr (of_lower he.1 (he.low (le_of_not_gt lt)).1)
  have ha : A.card ≤ W.outer.card := (card_le_card hs).trans card_image_le
  have hh : W.late.card + A.card = W.live.card :=
    card_filter_add_card_filter_not (s := W.live) (fun x => W.second x < W.first x)
  omega

lemma live_upper : W.live.card ≤ 2*W.outer.card := by
  have hs : W.early ⊆ W.outer.image W.T := by
    intro x hx
    obtain ⟨h,lt⟩ := mem_filter.mp hx
    have he := mem_live.mp h
    exact mem_image.mpr (of_lower he.1 (he.low lt.le).1)
  have hv := (card_le_card hs).trans card_image_le
  have := W.early_card
  omega

lemma matched_lower : 2*W.live.card ≤ W.matched.card + 3*W.outer.card := by
  have h₁ : W.early ⊆ W.forward.image W.T := by
    intro x hx
    obtain ⟨h,lt⟩ := mem_filter.mp hx
    have he := mem_live.mp h
    obtain ⟨f,hf,ef⟩ := of_lower he.1 (he.low lt.le).1
    exact mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,ef ▸ hx⟩,ef⟩
  have h₂ : W.backward ⊆ W.outer := by
    intro f hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
    obtain ⟨h,lt⟩ := mem_filter.mp hx
    have he := mem_live.mp h
    exact mem_outer.mpr ⟨W.TAt he.1,(he.high lt.le).1⟩
  have h₃ : W.backward.card = W.late.card :=
    W.image_T (fun _ h => (mem_live.mp (mem_filter.mp h).1).1)
  have h₄ : (W.forward ∪ W.backward).card ≤ W.outer.card := card_le_card (union_subset (filter_subset _ _ : W.forward ⊆ W.outer) h₂)
  have h₅ : W.matched.card + (W.forward ∪ W.backward).card =
      W.forward.card + W.backward.card := card_inter_add_card_union _ _
  have := (card_le_card h₁).trans card_image_le
  have := W.early_card
  have := W.late_card
  omega

lemma matched_props (hx : x ∈ W.matched) : x ∈ W.outer ∧ W.T x ∈ W.early ∧
    W.T (W.T x) ∈ W.late ∧ W.T (W.T (W.T x)) = x := by
  obtain ⟨hf,hb⟩ := mem_inter.mp hx
  obtain ⟨ho,he⟩ := mem_filter.mp hf
  obtain ⟨y,hy,ey⟩ := mem_image.mp hb
  obtain ⟨hf,hu⟩ := mem_outer.mp ho
  obtain ⟨hx,lt⟩ := mem_filter.mp he
  have hm := mem_filter.mp hy
  have ht := triangle hf hu (mem_live.mp hx) (mem_live.mp hm.1) rfl ey lt hm.2
  exact ⟨ho,he,ht ▸ hy,by rw [ht,ey]⟩

lemma closed_lower : 3*W.matched.card ≤ W.closed.card := by
  let A := W.matched
  let B := A.image W.T
  let C := B.image W.T
  have ha : A ⊆ W.outer := fun _ h => (W.matched_props h).1
  have hb : B ⊆ W.early := by
    intro y h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (W.matched_props hx).2.1
  have hc : C ⊆ W.late := by
    intro y h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (W.matched_props hx).2.2.1
  have hab : Disjoint A B := disjoint_left.mpr fun _ hx hy =>
    (mem_live.mp (mem_filter.mp (hb hy)).1).2.1 (mem_outer.mp (ha hx)).2
  have hac : Disjoint A C := disjoint_left.mpr fun _ hx hy =>
    (mem_live.mp (mem_filter.mp (hc hy)).1).2.1 (mem_outer.mp (ha hx)).2
  have hbc : Disjoint B C := disjoint_left.mpr fun _ hx hy =>
    (mem_filter.mp (hb hx)).2.asymm (mem_filter.mp (hc hy)).2
  have h₁ : B.card = A.card := W.image_T fun _ h => (mem_outer.mp (ha h)).1
  have h₂ : C.card = B.card := W.image_T fun _ h => (mem_live.mp (mem_filter.mp (hb h)).1).1
  have hs : A ⊆ W.closed := fun x h => mem_filter.mpr ⟨mem_germs.mpr
    (mem_outer.mp (ha h)).1,closed_iff.mpr (W.matched_props h).2.2.2⟩
  have next {U : Finset Flag} (hu : U ⊆ W.closed) : U.image W.T ⊆ W.closed := by
    intro x hx
    obtain ⟨y,h,rfl⟩ := mem_image.mp hx
    obtain ⟨hy,he⟩ := mem_filter.mp (hu h)
    exact mem_filter.mpr ⟨mem_germs.mpr (W.TAt (mem_germs.mp hy)),
      closed_iff.mpr (congrArg W.T (closed_iff.mp he))⟩
  have hh : (A ∪ B ∪ C).card ≤ W.closed.card :=
    card_le_card (union_subset (union_subset hs (next hs)) (next (next hs)))
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hac,hbc⟩),card_union_of_disjoint hab,h₂,h₁] at hh
  change 3*A.card ≤ _
  omega

lemma counts (ho : N P 2 ≤ P.card) :
    (fans P (exceptions P)).card ≤ 28*P.card + 3 ∧
    (germs P \ W.closed).card ≤ 46*P.card := by
  have := W.live_lower
  have := W.live_upper
  have := W.card_outer
  have := W.matched_lower
  have := W.closed_lower
  have := flag_lower ho
  have := card_sdiff_add_card_eq_card (show W.closed ⊆ germs P from filter_subset _ _)
  omega

end Orchard.Sweep
