module

public import Orchard.Sharp

/-! Stability of ordinary lines under edits to a finite configuration. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Orchard

def edits (X P : Finset Point) := (X \ P) ∪ (P \ X)
def star (T : Finset Flat) (p : Point) := T.filter fun l => p ∈ l

variable {X P : Finset Point} {p : Point} {l : Flat}

lemma size_edits (X P : Finset Point) : P.card ≤ X.card + (edits X P).card := by
  have h : P \ X ⊆ edits X P := subset_union_right
  have := card_le_card h
  have := card_le_card_sdiff_add_card (s := P) (t := X)
  omega

lemma lost_point (hs : l ∈ spanned X) (hc : (onLine X l).card = 2)
    (hn : l ∉ rich P 2) : ∃ x ∈ edits X P, x ∈ l := by
  by_contra! h
  have he : onLine X l = onLine P l := by
    ext x
    rw [mem_onLine,mem_onLine]
    constructor
    · rintro ⟨hx,hl⟩
      exact ⟨by_contra fun hn => h x (mem_union_left _ (mem_sdiff.mpr ⟨hx,hn⟩)) hl,hl⟩
    · rintro ⟨hx,hl⟩
      exact ⟨by_contra fun hn => h x (mem_union_right _ (mem_sdiff.mpr ⟨hx,hn⟩)) hl,hl⟩
  rw [he] at hc
  exact hn (mem_rich.mpr ⟨mem_spanned_of_two hs (by omega : 1 < (onLine P l).card),hc⟩)

/-- Count ordinary lines surviving away from a chosen edited point p. -/
lemma away (hp : p ∈ edits X P)
    (h : ∀ x ∈ edits X P, (star (rich X 2) x).card ≤ 2) :
    N X 2 + (star (rich P 2) p).card ≤ N P 2 + (edits X P).card * 2 := by
  let T := star (rich P 2) p
  have hs : rich X 2 ⊆ (rich P 2 \ T) ∪ (edits X P).biUnion (star (rich X 2)) := by
    intro l hl
    by_cases he : l ∈ rich P 2
    · by_cases hi : p ∈ l
      · exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hl,hi⟩⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨he,fun h => hi (mem_filter.mp h).2⟩)
    obtain ⟨ha,hb⟩ := mem_rich.mp hl
    obtain ⟨x,hx,hxl⟩ := lost_point ha hb he
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hl,hxl⟩⟩)
  have hc := sum_le_card_nsmul (edits X P) (fun x => (star (rich X 2) x).card) 2 h
  rw [smul_eq_mul] at hc
  have hh := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans hc) _))
  have ht := card_sdiff_add_card_eq_card (show T ⊆ rich P 2 from filter_subset _ _)
  change (rich X 2).card + T.card ≤ (rich P 2).card + _
  omega

/-- Keeping a point p fixed costs at most one line of its pencil per other edit. -/
lemma survive_pencil {T : Finset Flat} (hT : T ⊆ rich X 2)
    (hp : ∀ l ∈ T, p ∈ l) (he : p ∉ edits X P) :
    T.card ≤ (star (rich P 2) p).card + (edits X P).card := by
  have hs : T ⊆ star (rich P 2) p ∪ (edits X P).biUnion (star T) := by
    intro l hl
    by_cases ha : l ∈ rich P 2
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,hp l hl⟩)
    obtain ⟨hb,hc⟩ := mem_rich.mp (hT hl)
    obtain ⟨x,hx,hxl⟩ := lost_point hb hc ha
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hl,hxl⟩⟩)
  have hh : ∀ x ∈ edits X P, (star T x).card ≤ 1 := by
    intro x hx
    have ne : p ≠ x := fun e => he (e.symm ▸ hx)
    apply card_le_one.mpr
    intro l hl k hk
    obtain ⟨hl,hxl⟩ := mem_filter.mp hl
    obtain ⟨hk,hxk⟩ := mem_filter.mp hk
    exact (join_eq (mem_rich.mp (hT hl)).1 (hp l hl) hxl ne).symm.trans
      (join_eq (mem_rich.mp (hT hk)).1 (hp k hk) hxk ne)
  have hc := sum_le_card_nsmul (edits X P) (fun x => (star T x).card) 1 hh
  rw [smul_eq_mul,mul_one] at hc
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans hc) _))

/-- A large collinear subset and an exterior point. -/
theorem near_line (hl : l ∈ spanned P) (hp : p ∈ P) (hn : p ∉ l) :
    (onLine P l).card ≤ N P 2 + (P \ onLine P l).card := by
  let A := onLine P l
  let X := insert p A
  let f (x : Point) := joinPair (p,x)
  have ne : ∀ x ∈ A, p ≠ x := fun x hx e => hn (e.symm ▸ (mem_onLine.mp hx).2)
  have uniq : ∀ x ∈ A, ∀ y ∈ A, y ∈ f x → x = y := by
    intro x hx y hy hyx
    by_contra h
    have h₁ := join_eq hl (mem_onLine.mp hx).2 (mem_onLine.mp hy).2 h
    have h₂ := join_eq (join_mem (mem_insert_self p A) (mem_insert_of_mem hx) (ne x hx))
      (show x ∈ f x from right_mem_affineSpan_pair _ _ _) hyx h
    rw [← h₁,h₂] at hn
    exact hn (left_mem_affineSpan_pair _ _ _)
  have hi : Set.InjOn f A := by
    intro x hx y hy he
    apply uniq x hx y hy
    rw [he]
    exact right_mem_affineSpan_pair _ _ _
  have hr : A.image f ⊆ rich X 2 := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    refine mem_rich.mpr ⟨join_mem (mem_insert_self _ _) (mem_insert_of_mem hx) (ne x hx),
      card_eq_two.mpr ⟨p,x,ne x hx,?_⟩⟩
    ext y
    rw [mem_insert,mem_singleton,mem_onLine]
    constructor
    · rintro ⟨hy,hyx⟩
      rcases mem_insert.mp hy with hy|hy
      · exact Or.inl hy
      · exact Or.inr (uniq x hx y hy hyx).symm
    · rintro (rfl|rfl)
      · exact ⟨mem_insert_self _ _,left_mem_affineSpan_pair _ _ _⟩
      · exact ⟨mem_insert_of_mem hx,right_mem_affineSpan_pair _ _ _⟩
  have hX : X ⊆ P := insert_subset hp (filter_subset _ _)
  have hs : edits X P ⊆ P \ A := by
    intro x hx
    rcases mem_union.mp hx with he|he
    · exact False.elim ((mem_sdiff.mp he).2 (hX (mem_sdiff.mp he).1))
    · exact mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,fun e => (mem_sdiff.mp he).2 (mem_insert_of_mem e)⟩
  have he : p ∉ edits X P := by simp [edits, X,hp]
  have hh : ∀ k ∈ A.image f, p ∈ k := by
    intro k hk
    obtain ⟨x,_,rfl⟩ := mem_image.mp hk
    exact left_mem_affineSpan_pair _ _ _
  have hc := survive_pencil hr hh he
  rw [card_image_of_injOn hi] at hc
  exact hc.trans (Nat.add_le_add (card_filter_le _ _) (card_le_card hs))

/-- Ordinary lines near a cubic, with explicit loss, using the same error term
as for the orchard bound. Even closure under chords is unnecessary here. -/
theorem cubic_ordinary {A : Finset Point} (ha : A ⊆ P)
    {G : Type} [AddCommGroup G] (C : Chords A G)
    (tors : TorsionBounds C.labels) (pencils : ∀ p ∈ P \ A, C.Pencil p)
    (hm : 60 * (P \ A).card + 48 ≤ A.card) :
    P.card ≤ N P 2 + 7 * (P \ A).card + 3 := by
  have ht := C.bound tors (by omega)
  have eq := C.all_pairs
  have hs : rich A 2 ⊆ rich P 2 ∪ (P \ A).biUnion (through A) := by
    intro l hl
    by_cases he : l ∈ rich P 2
    · exact mem_union_left _ he
    obtain ⟨h,h'⟩ := mem_rich.mp hl
    obtain ⟨x,hx,hxl⟩ := lost_point h h' he
    have hx' : x ∈ P \ A := by
      rcases mem_union.mp hx with e|e
      · exact False.elim ((mem_sdiff.mp e).2 (ha (mem_sdiff.mp e).1))
      · exact e
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx',mem_filter.mpr ⟨hl,hxl⟩⟩)
  have hc : N A 2 ≤ N P 2 + ∑ p ∈ P \ A, (through A p).card :=
    (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have h := sum_le_sum (s := P \ A) fun p hp =>
    C.pencil_bound (mem_sdiff.mp hp).2 (pencils p hp)
  rw [← mul_sum,sum_const,smul_eq_mul] at h
  have hh : 4 * (∑ p ∈ P \ A, (through A p).card) ≤ (errors C.labels).card + 24*(P \ A).card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < A.card by omega)
    nlinarith only [h, Nat.mul_le_mul_right (errors C.labels).card
      (show 20 * (P \ A).card ≤ A.card by omega)]
  have hsize := card_sdiff_add_card_eq_card ha
  omega

end Orchard
