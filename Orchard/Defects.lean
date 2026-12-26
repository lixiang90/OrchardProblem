module

public import Orchard.Count

/-! Pass from non-triangular sectors to entire exceptional crossings, then
take two layers of neighbours. Each new crossing is a triple point. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical
variable {P : Finset Point}

lemma enlarge {A B U : Finset Flat}
    (h : ∀ l ∈ B, l ∉ A → l ∈ rich P 3 ∧ l ∈ U) :
    (fans P B).card ≤ (fans P A).card + 6*U.card := by
  have hs : fans P B ⊆ fans P A ∪ fans P (B \ A) := by
    intro x hx
    obtain ⟨hx,hp⟩ := mem_fans.mp hx
    by_cases e : x.l ∈ A
    · exact mem_union_left _ (mem_fans.mpr ⟨e,hp⟩)
    exact mem_union_right _ (mem_fans.mpr ⟨mem_sdiff.mpr ⟨hx,e⟩,hp⟩)
  have hc : (fans P (B \ A)).card = (B \ A).card * 6 := by
    rw [card_fans]
    apply sum_const_nat
    intro l hl
    obtain ⟨hl,n⟩ := mem_sdiff.mp hl
    rw [(mem_rich.mp (h l hl n).1).2]
  have hu : B \ A ⊆ U := fun _ h' => (h _ (mem_sdiff.mp h').1 (mem_sdiff.mp h').2).2
  have := card_le_card hu
  have := (card_le_card hs).trans (card_union_le _ _)
  omega

namespace Sweep
variable (W : Sweep P)
def irregular := (spanned P).filter fun l => ¬ W.system.Regular l
def rough := (spanned P).filter fun l => ¬ W.system.Patch l
def unsafeLines := (spanned P).filter fun l => ¬ W.system.Clean l

lemma irregular_count (ho : N P 2 ≤ P.card) :
    (fans P W.irregular).card ≤ 316*P.card + 3 := by
  let A := (germs P \ W.closed) ∪ W.ends
  have ht : (fans P W.irregular).card ≤
      (fans P (exceptions P)).card + 6*(A.image Flag.l).card := by
    apply enlarge
    intro l hl hn
    obtain ⟨hl,h⟩ := mem_filter.mp hl
    have hh : l ∈ rich P 3 := by_contra fun n => hn (mem_sdiff.mpr ⟨hl,n⟩)
    refine ⟨hh,?_⟩
    by_contra n
    apply h
    refine ⟨hh,?_⟩
    intro x e hx
    constructor
    · exact fun he => n (mem_image.mpr ⟨x,mem_union_right _
        (mem_ends.mpr ⟨hx,he⟩),e⟩)
    by_contra he
    exact n (mem_image.mpr ⟨x,mem_union_left _ (mem_sdiff.mpr ⟨mem_germs.mpr hx,
      fun h' => he (mem_filter.mp h').2⟩),e⟩)
  have hc : (A.image Flag.l).card ≤ (germs P \ W.closed).card + W.ends.card :=
    card_image_le.trans (card_union_le _ _)
  obtain ⟨h₁,h₂⟩ := W.counts ho
  have := W.card_ends
  omega

lemma layer {A B : Finset Flat}
    (hh : ∀ l ∈ B, l ∉ A → l ∈ rich P 3 ∧
      ∃ x : Flag, x.l = l ∧ Flag.At P x ∧ (W.cross x).l ∈ A) :
    (fans P B).card ≤ 7*(fans P A).card := by
  let U := (fans P A).image fun x => (W.cross x).l
  have ht : (fans P B).card ≤ (fans P A).card + 6*U.card := by
    apply enlarge
    intro l hl hn
    obtain ⟨hr,x,hx,ha,h⟩ := hh l hl hn
    exact ⟨hr,mem_image.mpr ⟨W.cross x,mem_fans.mpr ⟨h,(W.crossAt ha).2⟩,
      by simp [hx]⟩⟩
  have hu : U.card ≤ (fans P A).card := card_image_le
  omega

lemma rough_count : (fans P W.rough).card ≤ 7*(fans P W.irregular).card := by
  apply W.layer
  intro l hl hn
  obtain ⟨hl,h⟩ := mem_filter.mp hl
  have hr : W.system.Regular l := by_contra fun n => hn (mem_filter.mpr ⟨hl,n⟩)
  refine ⟨hr.1,?_⟩
  by_contra! he
  apply h
  refine ⟨hr,?_⟩
  intro x ex hx
  have ht : W.system.Regular (W.cross x).l :=
    by_contra fun n => he x ex hx (mem_filter.mpr ⟨(W.crossAt hx).1,n⟩)
  exact ht.1

lemma unsafe_count (ho : N P 2 ≤ P.card) :
    (fans P W.unsafeLines).card ≤ 15484*P.card + 147 := by
  have ht : (fans P W.unsafeLines).card ≤ 7*(fans P W.rough).card := by
    apply W.layer
    intro l hl hn
    obtain ⟨hl,h⟩ := mem_filter.mp hl
    have hr : W.system.Patch l := by_contra fun n => hn (mem_filter.mpr ⟨hl,n⟩)
    refine ⟨hr.1.1,?_⟩
    by_contra! he
    apply h
    refine ⟨hr,?_⟩
    intro x ex hx
    exact by_contra fun n => he x ex hx (mem_filter.mpr ⟨(W.crossAt hx).1,n⟩)
  have := W.rough_count
  have := W.irregular_count ho
  omega

end Sweep
end Orchard
