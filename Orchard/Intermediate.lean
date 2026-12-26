module

public import Orchard.ConicCover

/-! The intermediate trichotomy follows from just a mean bound for
local cubic covers. No exceptional-set estimate is needed as an input. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical
variable {P : Finset Point}

lemma small_components (hc : ∀ F : CubicForm, F.irred → (onCubic P F).card < 2^72)
    (hq : ∀ D : Conic, (onConic P D).card < 2^72) (F : CubicForm) :
    ∃ Y : Finset Flat, ∃ B : Finset Point, Y.card ≤ 3 ∧ (∀ l ∈ Y, IsLine l) ∧
      B.card ≤ 2^72 ∧ ∀ x ∈ onCubic P F, x ∈ Y.biUnion (onLine P) ∨ x ∈ B := by
  rcases cubic_classify F with h|⟨l,D,hl,he⟩|⟨l,m,k,hl,hm,hk,he⟩
  · exact ⟨∅,_,by simp,by simp,(hc F h).le,fun _ hx => .inr hx⟩
  · refine ⟨{l},_,by simp,by simpa using hl,(hq D).le,?_⟩
    intro x hx
    obtain ⟨hp,hx⟩ := mem_filter.mp hx
    rcases he x hx with h|h
    · exact .inl (mem_biUnion.mpr ⟨l,by simp,mem_onLine.mpr ⟨hp,h⟩⟩)
    exact .inr (mem_filter.mpr ⟨hp,h⟩)
  refine ⟨{l,m,k},∅,?_,?_,by simp,?_⟩
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (by simp)) _)
  · simp [hl,hm,hk]
  intro x hx
  obtain ⟨hp,hx⟩ := mem_filter.mp hx
  left
  rcases he x hx with h|h|h
  · exact mem_biUnion.mpr ⟨l,by simp,mem_onLine.mpr ⟨hp,h⟩⟩
  · exact mem_biUnion.mpr ⟨m,by simp,mem_onLine.mpr ⟨hp,h⟩⟩
  exact mem_biUnion.mpr ⟨k,by simp,mem_onLine.mpr ⟨hp,h⟩⟩

theorem StarCover.small (h : StarCover P)
    (hc : ∀ F : CubicForm, F.irred → (onCubic P F).card < 2^72)
    (hq : ∀ D : Conic, (onConic P D).card < 2^72) : LineCover P (2^16) (2^87) := by
  obtain ⟨U,hu,hs⟩ := h
  rcases P.eq_empty_or_nonempty with h|hn
  · exact ⟨∅,by simp,by simp,by simp [h]⟩
  obtain ⟨p,hp,hmin⟩ := exists_min_image P (fun p => (U p).card) hn
  have ht : (U p).card ≤ 2^14 := by
    have hh := (sum_le_sum hmin).trans hs
    rw [sum_const,smul_eq_mul,mul_comm (2^14)] at hh
    exact le_of_mul_le_mul_left hh (card_pos.mpr hn)
  choose Y B hy hl hb he using small_components hc hq
  have hc' : ((U p).biUnion Y).card ≤ (U p).card * 3 := card_biUnion_le.trans
    ((sum_le_card_nsmul (U p) _ 3 (fun F _ => hy F)).trans (by simp))
  have hb' : ((U p).biUnion B).card ≤ (U p).card * 2^72 := card_biUnion_le.trans
    ((sum_le_card_nsmul (U p) _ (2^72) (fun F _ => hb F)).trans (by simp))
  refine ⟨_,hc'.trans (by norm_num at ht ⊢; omega),?_,?_⟩
  · intro l h
    obtain ⟨F,_,h⟩ := mem_biUnion.mp h
    exact hl F l h
  have hx : P \ ((U p).biUnion Y).biUnion (onLine P) ⊆ insert p ((U p).biUnion B) := by
    intro x h
    obtain ⟨hx,hn⟩ := mem_sdiff.mp h
    by_cases n : x = p
    · exact mem_insert.mpr (.inl n)
    obtain ⟨F,hF,h⟩ := mem_biUnion.mp ((hu p hp).subset (mem_erase.mpr ⟨n,hx⟩))
    rcases he F x h with h|h
    · obtain ⟨l,hl,h⟩ := mem_biUnion.mp h
      exact (hn (mem_biUnion.mpr ⟨l,mem_biUnion.mpr ⟨F,hF,hl⟩,h⟩)).elim
    exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨F,hF,h⟩))
  exact (card_le_card hx).trans ((card_insert_le _ _).trans (by norm_num at ht hb' ⊢; omega))

theorem intermediate_at (h : StarCover P) (ho : N P 2 ≤ P.card) :
    AlmostCubic P (2^75) ∨ LineCover P (2^64) (P.card / 2 + 2^76) ∨
      LineCover P (2^16) (2^87) := by
  by_cases hc : ∃ F : CubicForm, F.irred ∧ 2^72 ≤ (onCubic P F).card
  · obtain ⟨F,hF,hm⟩ := hc
    exact .inl (h.large_cubic hF hm)
  by_cases hq : ∃ D : Conic, 2^72 ≤ (onConic P D).card
  · obtain ⟨D,hm⟩ := hq
    exact .inr (.inl (h.large_conic ho hm))
  push Not at hc hq
  exact .inr (.inr (h.small hc hq))

theorem intermediate_of_stars (stars : ∀ P, N P 2 ≤ P.card → StarCover P) :
    IntermediateStructure := fun P ho => intermediate_at (stars P ho) ho

end Orchard
