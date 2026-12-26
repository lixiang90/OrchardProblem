module

public import Orchard.Chords
public import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Orchard
variable {G : Type} [AddCommGroup G] {A P : Finset Point} {p : Point}

def through (A : Finset Point) (p : Point) :=
  (rich A 2).filter fun l => p ∈ l

/-- Separate triples with no exterior point, at least two, and exactly one. -/
theorem mixed_lines (ha : A ⊆ P) :
    N P 3 ≤ N A 3 + (spanned (P \ A)).card + ∑ p ∈ P \ A, (through A p).card := by
  let B := P \ A
  have hs : rich P 3 ⊆ (rich A 3 ∪ spanned B) ∪ B.biUnion (through A) := by
    intro l hl
    obtain ⟨hl,ht⟩ := mem_rich.mp hl
    have h : onLine B l = onLine P l \ onLine A l := by
      ext x
      simp only [mem_onLine, B, mem_sdiff]
      tauto
    have hc : (onLine B l).card + (onLine A l).card = 3 := by
      have hsub : onLine A l ⊆ onLine P l := by
        intro x hx
        exact mem_onLine.mpr ⟨ha (mem_onLine.mp hx).1, (mem_onLine.mp hx).2⟩
      rw [h, card_sdiff_add_card_eq_card hsub,ht]
    by_cases he : (onLine A l).card = 3
    · exact mem_union_left _ (mem_union_left _ (mem_rich.mpr
        ⟨mem_spanned_of_two hl (by omega : 1 < (onLine A l).card),he⟩))
    by_cases hb : 1 < (onLine B l).card
    · exact mem_union_left _ (mem_union_right _ (mem_spanned_of_two hl hb))
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (onLine B l).card)
    obtain ⟨hx,hxl⟩ := mem_onLine.mp hx
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx, mem_filter.mpr
      ⟨mem_rich.mpr ⟨mem_spanned_of_two hl (by omega : 1 < (onLine A l).card),
        by omega⟩, hxl⟩⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) card_biUnion_le))

theorem mixed_bound (ha : A ⊆ P) :
    N P 3 ≤ N A 3 + (P \ A).card * (P \ A).card + ∑ p ∈ P \ A, (through A p).card := by
  have hb : (spanned (P \ A)).card ≤ (P \ A).card * (P \ A).card :=
    card_image_le.trans (by rw [offDiag_card]; omega)
  exact (mixed_lines ha).trans (Nat.add_le_add_right (Nat.add_le_add_left hb _) _)

namespace Chords
variable (C : Chords A G)

/-- Tangents at points of A meeting a second point of A and passing through p. -/
def tangents (p : Point) :=
  (spanned A).filter fun l => p ∈ l ∧ ∃ x ∈ onLine A l, ∃ y ∈ onLine A l,
    x ≠ y ∧ third (C.lab x) (C.lab y) = C.lab x

/-- Geometric input at an exterior point. Even when the third point is at
infinity, it specifies a unique member of the pencil through p. -/
structure Pencil (p : Point) : Prop where
  unique : ∀ t : G, ∃ l : Flat, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → p ∈ joinPair (x,y) →
    third (C.lab x) (C.lab y) = t → joinPair (x,y) = l
  polar : (C.tangents p).card ≤ 6

lemma missing {l : Flat} (hl : l ∈ through A p \ C.tangents p) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ joinPair (x,y) = l ∧
      third (C.lab x) (C.lab y) ∉ C.labels := by
  obtain ⟨h,hn⟩ := mem_sdiff.mp hl
  obtain ⟨h,hp⟩ := mem_filter.mp h
  obtain ⟨hs,hc⟩ := mem_rich.mp h
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (by omega : 1 < (onLine A l).card)
  obtain ⟨ha,hal⟩ := mem_onLine.mp hx
  obtain ⟨hb,hbl⟩ := mem_onLine.mp hy
  have e := join_eq hs hal hbl ne
  refine ⟨x,ha,y,hb,ne,e,?_⟩
  intro ht
  obtain ⟨z,hz,he⟩ := mem_image.mp ht
  by_cases hzx : z = x
  · subst z
    exact hn (mem_filter.mpr ⟨hs,hp,x,hx,y,hy,ne,he.symm⟩)
  by_cases hzy : z = y
  · subst z
    exact hn (mem_filter.mpr ⟨hs,hp,y,hy,x,hx,ne.symm,(third_comm _ _).trans he.symm⟩)
  have ht' := C.exactly_three ha hb hz ne hzx hzy he
  rw [e] at ht'
  omega

lemma pencil_bound (hp : p ∉ A) (D : C.Pencil p) :
    A.card * (through A p).card ≤ 5 * (errors C.labels).card + 6 * A.card := by
  let S := through A p \ C.tangents p
  choose! x hx y hy h using fun l (hl : l ∈ S) => C.missing hl
  have hs : ∀ l ∈ S, l ∈ spanned A ∧ p ∈ l := by
    intro l hl
    obtain ⟨hr,hp⟩ := mem_filter.mp (mem_sdiff.mp hl).1
    exact ⟨(mem_rich.mp hr).1,hp⟩
  have hinj : ∀ u : Flat → Point, (∀ l ∈ S, u l ∈ A) → (∀ l ∈ S, u l ∈ l) →
      Set.InjOn (fun l => C.lab (u l)) S := by
    intro u hu hul
    have hj : ∀ l ∈ S, joinPair (p,u l) = l :=
      fun l hl => join_eq (hs l hl).1 (hs l hl).2 (hul l hl)
        (fun e => hp (e.symm ▸ hu l hl))
    intro l hl k hk he
    have e := C.inj (hu l hl) (hu k hk) he
    exact (hj l hl).symm.trans ((congrArg (fun a => joinPair (p,a)) e).trans (hj k hk))
  have ix := hinj x hx (fun l hl => by
    have he := (h l hl).2.1
    exact (show x l ∈ joinPair (x l,y l) from left_mem_affineSpan_pair _ _ _) |>
      fun hi => Eq.mp (congrArg (fun k : Flat => x l ∈ k) he) hi)
  have iy := hinj y hy (fun l hl => by
    have he := (h l hl).2.1
    exact Eq.mp (congrArg (fun k : Flat => y l ∈ k) he)
      (show y l ∈ joinPair (x l,y l) from right_mem_affineSpan_pair _ _ _))
  have ht : ∀ t, (S.filter fun l => third (C.lab (x l)) (C.lab (y l)) = t).card ≤ 1 := by
    intro t
    obtain ⟨L,hL⟩ := D.unique t
    have he : ∀ l ∈ S, third (C.lab (x l)) (C.lab (y l)) = t → l = L := by
      intro l hl hz
      have eq := (h l hl).2.1
      exact eq.symm.trans (hL _ (hx l hl) _ (hy l hl) (h l hl).1
        (by rw [eq]; exact (hs l hl).2) hz)
    apply card_le_one.mpr
    intro l hl k hk
    obtain ⟨hl,hl'⟩ := mem_filter.mp hl
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    exact (he l hl hl').trans (he k hk hk').symm
  have H := missing_matching C.labels S _ _ 1 ix iy (fun l hl => C.label_in (hx l hl))
    (fun l hl => C.label_in (hy l hl)) (fun l hl => (h l hl).2.2) ht
  rw [C.size] at H
  have hm : (through A p).card ≤ S.card + 6 :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left D.polar _)
  nlinarith only [H,Nat.mul_le_mul_left A.card hm]

end Chords
end Orchard
