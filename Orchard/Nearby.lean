module

public import Orchard.AllCubics

/-! Exclude a neighbourhood of any irreducible cubic. A singular point
costs at most one triple per exterior point, so remove it separately. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical
variable {P : Finset Point} {F : CubicForm} {p : Point}

lemma near_smooth (hi : F.irred) (hn : 10*(P \ regularPart P F).card + 31 ≤ P.card) :
    N P 3 ≤ orchardNumber P.card := by
  obtain ⟨G,inst,⟨D⟩⟩ := cubic_law F hi
  obtain ⟨C,hC⟩ := D.label P
  have hs : regularPart P F ⊆ P := (filter_subset _ _).trans (filter_subset _ _)
  have eq := card_sdiff_add_card_eq_card hs
  have hm : 9*(P \ regularPart P F).card + 24 ≤ (regularPart P F).card := by omega
  have he := exterior_penalty hs C (D.torsion _) (D.pencil hi C hC) hm
  rw [floor_iff (by omega)]
  by_cases hz : (P \ regularPart P F).card = 0
  · simp only [hz,zero_mul,mul_zero,add_zero] at he
    nlinarith only [he]
  have hh : 4*(P \ regularPart P F).card + 36 ≤ (regularPart P F).card := by omega
  nlinarith only [he,Nat.mul_le_mul_right (P \ regularPart P F).card hh]

lemma delete_singular (hi : F.irred) (hp : p ∈ onCubic P F) (hs : ¬ F.smooth p) :
    N P 3 ≤ N (P.erase p) 3 + (P \ onCubic P F).card := by
  have hall : onCubic (onCubic P F) F = onCubic P F := by ext; simp [onCubic]
  have hh : rich P 3 ⊆ rich (P.erase p) 3 ∪
      (P \ onCubic P F).image (fun q => joinPair (p,q)) := by
    intro l hl
    obtain ⟨hl,hc⟩ := mem_rich.mp hl
    by_cases ha : p ∈ l
    · apply mem_union_right
      by_contra h
      have he : onLine (onCubic P F) l = onLine P l := by
        ext y
        rw [mem_onLine,mem_onLine]
        refine ⟨fun h => ⟨(mem_filter.mp h.1).1,h.2⟩,fun h₁ => ⟨?_,h₁.2⟩⟩
        by_contra hn
        have ne : p ≠ y := fun e => hn (e ▸ hp)
        exact h (mem_image.mpr ⟨y,mem_sdiff.mpr ⟨h₁.1,hn⟩,join_eq hl ha h₁.2 ne⟩)
      have he' := (congrArg card he).trans hc
      exact singular_unused hi hall hp hs l (mem_rich.mpr ⟨mem_spanned_of_two hl
        (by omega : 1 < (onLine (onCubic P F) l).card),he'⟩) ha
    have he : onLine (P.erase p) l = onLine P l := by
      ext y
      rw [mem_onLine,mem_onLine,mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun e => ha (e ▸ h.2),h.1⟩,h.2⟩⟩
    have he' := (congrArg card he).trans hc
    exact mem_union_left _ (mem_rich.mpr ⟨mem_spanned_of_two hl
      (by omega : 1 < (onLine (P.erase p) l).card),he'⟩)
  exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem near_irreducible (hi : F.irred) (hn : 10*(P \ onCubic P F).card + 32 ≤ P.card) :
    N P 3 ≤ orchardNumber P.card := by
  by_cases he : regularPart P F = onCubic P F
  · exact near_smooth hi (by rw [he]; omega)
  have ha : regularPart P F ⊆ onCubic P F := filter_subset _ _
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (onCubic P F \ regularPart P F).card by
    have h := card_lt_card (show regularPart P F ⊂ onCubic P F from ⟨ha,
      fun h => he (Subset.antisymm ha h)⟩)
    rw [card_sdiff_of_subset ha]; omega)
  obtain ⟨hp',hh⟩ := mem_sdiff.mp hp
  have hs : ¬ F.smooth p := fun h => hh (mem_filter.mpr ⟨hp',h⟩)
  have hu : P.erase p \ regularPart (P.erase p) F ⊆ P \ onCubic P F := by
    intro q hq
    obtain ⟨hq,hn⟩ := mem_sdiff.mp hq
    refine mem_sdiff.mpr ⟨(mem_erase.mp hq).2,?_⟩
    intro hc
    have hx : q ∈ onCubic P F \ regularPart P F := mem_sdiff.mpr ⟨hc,fun h =>
      hn (mem_filter.mpr ⟨mem_filter.mpr ⟨hq,(mem_filter.mp hc).2⟩,(mem_filter.mp h).2⟩)⟩
    exact (mem_erase.mp hq).1 (card_le_one.mp (at_most_one_singular hi P) q hx p hp)
  have hc := card_erase_add_one (mem_filter.mp hp').1
  have hb := near_smooth (P := P.erase p) hi (by have := card_le_card hu; omega)
  have hd := delete_singular hi hp' hs
  rw [floor_iff (by omega)] at hb ⊢
  rw [← hc] at hn ⊢
  nlinarith only [hb,hd,hn]

end Orchard
