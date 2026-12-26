module

public import Orchard.LocalCover
public import Orchard.Ends

/-! Global incidence budgets for a set reaching the orchard count. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical

def Competitive (P : Finset Point) : Prop :=
  3 ≤ P.card ∧ orchardNumber P.card ≤ N P 3

namespace Competitive
variable {P : Finset Point} (h : Competitive P)
include h

lemma ordinary : N P 2 ≤ P.card := (counter_budget h.1 h.2).1

/-- All non-triple lines together, counted by ordered pairs. -/
lemma budget : (∑ l ∈ exceptions P, weight P l) + 1 ≤ 2*P.card := by
  have hh := sum_sdiff (show rich P 3 ⊆ spanned P from filter_subset _ _)
    (f := weight P)
  rw [rich_sum,pair_count] at hh
  have := floor_lower h.1 h.2
  unfold exceptions
  omega

lemma exceptional_flags : (fans P (exceptions P)).card ≤ 4*P.card := by
  rw [card_fans]
  have he : ∀ l ∈ exceptions P, 2 * (onLine P l).card ≤ 2 * weight P l := by
    intro l hl
    have hs := Sweep.size (mem_sdiff.mp hl).1
    have := Nat.mul_le_mul_right (onLine P l).card hs
    rw [weight,offDiag_card]
    omega
  have hh := sum_le_sum he
  simp only [← mul_sum] at hh ⊢
  have := h.budget
  omega

lemma flags : 6*(spanned P).card ≤ (germs P).card + 2*P.card := by
  have ht : ∀ l ∈ spanned P, 6 ≤
      2 * (onLine P l).card + (if l ∈ rich P 2 then 2 else 0) := by
    intro l hl
    have := Sweep.size hl
    simp only [mem_rich,hl,true_and]
    split <;> omega
  have he := sum_le_sum ht
  rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr (show rich P 2 ⊆ spanned P from filter_subset _ _),
    sum_const,smul_eq_mul,← card_fans] at he
  have ho := h.ordinary
  unfold N at ho
  unfold germs
  omega

lemma open_bound (W : Sweep P) : W.openCorners.card ≤ 6*P.card := by
  have := W.live_account
  have := W.loss_estimate
  have := W.card_ends
  have := W.card_outer
  have := W.matched_lower
  have := W.interior_lower
  have := h.flags
  have := h.ordinary
  have := W.corner_count
  omega

omit h in
/-- A bad patch has a non-triple crossing at its centre or boundary,
or a sector outside the triangles with finite first side. -/
lemma rough_cases (W : Sweep P) (hn : 4 ≤ P.card) {l : Flat} (hl : l ∈ W.rough)
    (n₁ : l ∉ exceptions P) :
    l ∈ rich P 3 ∧ l ∈ (W.openCorners.image Flag.l) ∪
      ((fans P (exceptions P)).image fun x => (W.cross x).l) := by
  obtain ⟨hl,hr⟩ := mem_filter.mp hl
  have hh : l ∈ rich P 3 := by_contra fun n => n₁ (mem_sdiff.mpr ⟨hl,n⟩)
  refine ⟨hh,?_⟩
  by_contra n
  apply hr
  constructor
  · by_contra bad
    exact n (mem_union_left _ (mem_image.mpr (W.finite_corner hh hn bad)))
  intro x e hx
  by_contra he
  have ht := W.crossAt hx
  have hs : W.cross x ∈ fans P (exceptions P) := mem_fans.mpr ⟨mem_sdiff.mpr ⟨ht.1,he⟩,ht.2⟩
  exact n (mem_union_right _ (mem_image.mpr ⟨W.cross x,hs,by simp [e]⟩))

lemma rough_flags (W : Sweep P) (hn : 4 ≤ P.card) :
    (fans P W.rough).card ≤ 64*P.card := by
  let A := W.openCorners
  let S := fans P (exceptions P)
  let U := (A.image Flag.l) ∪ (S.image fun x => (W.cross x).l)
  have hb : (fans P W.rough).card ≤ S.card + 6*U.card := by
    apply enlarge
    intro l hl n₁
    exact rough_cases W hn hl n₁
  have hu : U.card ≤ A.card + S.card := (card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le)
  have hs : S.card ≤ 4*P.card := h.exceptional_flags
  have := h.open_bound W
  unfold A at hu
  omega

end Competitive
end Orchard
