module

public import Orchard.Flags

/-! Each live inner sector uses exactly one of the two outer positions. A matched sector gives three closed
flags. All constants include the ends of the affine diagram. -/
@[expose] public section
noncomputable section
namespace Orchard.Sweep
open Finset
open scoped Classical
variable {P : Finset Point} (W : Sweep P) {x : Flag}

def early := W.live.filter fun x => W.first x ≤ W.second x
def late := W.live.filter fun x => W.second x < W.first x
def forward := W.outer.filter fun f => W.T f ∈ W.early
def backward := W.late.image W.T
def matched := W.forward ∩ W.backward
def closed := (germs P).filter W.system.Closed

lemma image_T {B : Finset Flag} (hb : ∀ x ∈ B, Flag.At P x) :
    (B.image W.T).card = B.card :=
  card_image_iff.mpr (fun x hx y hy h => Tinj (hb x hx) (hb y hy) h)

lemma live_partition : W.early.card + W.late.card = W.live.card := by
  simpa only [early,late,not_le] using
    card_filter_add_card_filter_not (s := W.live) (fun x => W.first x ≤ W.second x)

lemma late_bound : W.late.card ≤ W.outer.card := by
  have hs : W.late.image W.T ⊆ W.outer := by
    intro f hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
    obtain ⟨h,lt⟩ := mem_filter.mp hx
    have he := mem_live.mp h
    exact mem_outer.mpr ⟨W.TAt he.1,(he.high lt.le).1⟩
  have hh : (W.late.image W.T).card = W.late.card :=
    W.image_T (fun _ h => (mem_live.mp (mem_filter.mp h).1).1)
  exact hh ▸ card_le_card hs

lemma live_upper : W.live.card ≤ 2*W.outer.card := by
  have hs : W.early ⊆ W.outer.image W.T := by
    intro x hx
    obtain ⟨h,lt⟩ := mem_filter.mp hx
    have he := mem_live.mp h
    exact mem_image.mpr (of_lower he.1 (he.low lt).1)
  have hv := (card_le_card hs).trans card_image_le
  have := W.live_partition
  have := W.late_bound
  omega

lemma matched_lower : W.live.card ≤ W.matched.card + W.outer.card := by
  have h₁ : W.early ⊆ W.forward.image W.T := by
    intro x hx
    obtain ⟨h,lt⟩ := mem_filter.mp hx
    have he := mem_live.mp h
    obtain ⟨f,hf,ef⟩ := of_lower he.1 (he.low lt).1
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
  have := W.live_partition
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

/-- All three vertices are distinct, so an open edge never belongs to
a counted triangular sector. -/
def interior := (germs P).filter fun x => W.T (W.T (W.T x)) = x ∧
  x.l ≠ (W.T x).l ∧ (W.T x).l ≠ (W.T (W.T x)).l ∧ (W.T (W.T x)).l ≠ x.l

lemma matched_interior : W.matched ⊆ W.interior := by
  intro f hf
  obtain ⟨ho,hx,hy,he⟩ := W.matched_props hf
  let x := W.T f
  let y := W.T x
  obtain ⟨ha,hu⟩ := mem_outer.mp ho
  have hl : W.Live x := mem_live.mp (mem_filter.mp hx).1
  have hr : W.Live y := mem_live.mp (mem_filter.mp hy).1
  have ex : W.cross x = W.rot f := W.cross_cross _
  have ey : W.T y = f := he
  have nx := hl.left_hit (mem_filter.mp hx).2
  have ny := hr.right_hit (mem_filter.mp hy).2.le
  have ed : x.dir = f.dir := by
    have hh := cross_dir nx
    rw [ex,rot_max hu] at hh
    simpa using hh.symm
  have de : y.dir = !x.dir := by
    have hh := cross_dir (x := W.rot y) (W := W) ny
    change (W.T y).dir = _ at hh
    rw [ey,rot_dir hr.2.1] at hh
    rw [ed,hh,Bool.not_not]
  have h₁ := (cross_step nx).lt
  have h₂ := (hr.right ny).lt
  rw [ex,rot_l] at h₁
  rw [ey,de,t_not,t_not,neg_lt_neg_iff] at h₂
  exact mem_filter.mpr ⟨mem_germs.mpr ha,he,
    fun e => h₁.ne (congrArg _ e.symm),fun e => (h₁.trans h₂).ne (congrArg _ e),
    fun e => h₂.ne (congrArg _ e.symm)⟩

lemma interior_next {U : Finset Flag} (hu : U ⊆ W.interior) :
    U.image W.T ⊆ W.interior := by
  intro x hx
  obtain ⟨y,h,rfl⟩ := mem_image.mp hx
  obtain ⟨hy,he,h₁,h₂,h₃⟩ := mem_filter.mp (hu h)
  exact mem_filter.mpr ⟨mem_germs.mpr (W.TAt (mem_germs.mp hy)),congrArg W.T he,h₂,
    by rw [he]; exact h₃,by rw [he]; exact h₁⟩

lemma interior_closed : W.interior ⊆ W.closed := by
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,closed_iff.mpr (mem_filter.mp hx).2.1⟩

lemma interior_lower : 3*W.matched.card ≤ W.interior.card := by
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
    (mem_filter.mp (hc hy)).2.not_ge (mem_filter.mp (hb hx)).2
  have h₁ : B.card = A.card := W.image_T fun _ h => (mem_outer.mp (ha h)).1
  have h₂ : C.card = B.card := W.image_T fun _ h => (mem_live.mp (mem_filter.mp (hb h)).1).1
  have hs : A ⊆ W.interior := W.matched_interior
  have hh : (A ∪ B ∪ C).card ≤ W.interior.card :=
    card_le_card (union_subset (union_subset hs (W.interior_next hs))
      (W.interior_next (W.interior_next hs)))
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hac,hbc⟩),card_union_of_disjoint hab,h₂,h₁] at hh
  change 3*A.card ≤ _
  omega

lemma closed_lower : 3*W.matched.card ≤ W.closed.card :=
  W.interior_lower.trans (card_le_card W.interior_closed)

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
