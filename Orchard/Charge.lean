module

public import Orchard.Concentration
public import Orchard.Sparse

/-! Charge a point missed by the run cubics once, even when a new
cubic would have room for many more points. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical
variable {P : Finset Point} {T : Point → Finset CubicForm} {p : Point} {b : ℕ}

def slack (P : Finset Point) := 4*P.card - (fans P (exceptions P)).card

lemma slack_limit (h : Competitive P) : 108*(removed P 55).card ≤ slack P := by
  have hh (l) (hl : l ∈ exceptions P) : 2*(onLine P l).card +
      (if 55 < (onLine P l).card then 108*(onLine P l).card else 0) ≤ 2*weight P l := by
    have h₁ := Sweep.size (mem_sdiff.mp hl).1
    rw [weight,offDiag_card]
    split
    · rename_i h₂
      have := Nat.mul_le_mul_right (onLine P l).card (show 56 ≤ (onLine P l).card from h₂)
      omega
    have := Nat.mul_le_mul_right (onLine P l).card h₁
    omega
  have hv := sum_le_sum hh
  rw [sum_add_distrib,← card_fans,← sum_filter,← mul_sum,← mul_sum] at hv
  have hd : (removed P 55).card ≤ ∑ l ∈ LongLines P 55, (onLine P l).card := card_biUnion_le
  unfold slack
  unfold LongLines at hd
  have := h.budget
  omega

lemma conic_186 (h : Competitive P) (hn : 6592 ≤ P.card) (D : Conic) :
    (onConic P D).card ≤ 186 := by
  obtain ⟨he,hb⟩ := conic_bounds h (h.cover (by omega)) D
  by_contra! hu
  have hh := Nat.mul_le_mul_left ((onConic P D).card-187)
    (show 2*(onConic P D).card + 2*187 ≤ P.card by omega)
  nlinarith only [hh,he,hn,Nat.sub_add_cancel (show 187 ≤ (onConic P D).card from hu),
    congrArg (fun y => y*P.card) (Nat.sub_add_cancel (show 187 ≤ (onConic P D).card from hu)),
    congrArg (fun y => y*(onConic P D).card) (Nat.sub_add_cancel
      (show 187 ≤ (onConic P D).card from hu))]

lemma off_center_limit (hb : 244 ≤ b) (hc : ∀ F : CubicForm, F.irred →
    (onCubic P F).card ≤ b+1) (hq : ∀ D : Conic, (onConic P D).card ≤ 186)
    (hp : p ∈ P) (F : CubicForm) (hz : ZeroAt F p) :
    ((onCubic (trimmed P 55) F).erase p).card ≤ b := by
  let S := trimmed P 55
  have ht (l) (hl : IsLine l) : (onLine S l).card ≤ 55 := trimmed_limit (by decide) hl
  rcases cubic_classify F with h|⟨l,D,hl,he⟩|⟨l,m,j,hl,hm,hj,he⟩
  · have hs : (onCubic S F).erase p ⊆ (onCubic P F).erase p := by
      intro x hx
      obtain ⟨ne,hh⟩ := mem_erase.mp hx
      exact mem_erase.mpr ⟨ne,mem_filter.mpr
        ⟨(mem_sdiff.mp (mem_filter.mp hh).1).1,(mem_filter.mp hh).2⟩⟩
    apply (card_le_card hs).trans
    have hm : p ∈ onCubic P F := mem_filter.mpr ⟨hp,hz⟩
    rw [card_erase_of_mem hm]
    have := hc F h
    omega
  · have hs : (onCubic S F).erase p ⊆ onLine S l ∪ onConic P D := by
      intro x hx
      obtain ⟨hp,hx⟩ := mem_filter.mp (mem_erase.mp hx).2
      rcases he x hx with h|h
      · exact mem_union_left _ (mem_onLine.mpr ⟨hp,h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
    exact (card_le_card hs).trans ((card_union_le _ _).trans
      (by have := ht l hl; have := hq D; omega))
  have hs : (onCubic S F).erase p ⊆ onLine S l ∪ onLine S m ∪ onLine S j := by
    intro x hx
    obtain ⟨hp,hx⟩ := mem_filter.mp (mem_erase.mp hx).2
    rcases he x hx with h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_onLine.mpr ⟨hp,h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_onLine.mpr ⟨hp,h⟩))
    exact mem_union_right _ (mem_onLine.mpr ⟨hp,h⟩)
  apply (card_le_card hs).trans
  have := card_union_le (onLine S l) (onLine S m)
  have := card_union_le (onLine S l ∪ onLine S m) (onLine S j)
  have := ht l hl
  have := ht m hm
  have := ht j hj
  omega

lemma point_cost (hb : 244 ≤ b) (hc : ∀ F : CubicForm, F.irred →
    (onCubic P F).card ≤ b+1) (hq : ∀ D : Conic, (onConic P D).card ≤ 186)
    (hp : p ∈ P) (ht : ∀ F ∈ T p, ZeroAt F p) :
    P.card ≤ b*(T p).card + (omitted P T p).card + 1 + (removed P 55).card := by
  let B (F : CubicForm) := (onCubic (trimmed P 55) F).erase p
  let Y := (T p).biUnion B
  have he : Y.card ≤ b*(T p).card := card_biUnion_le.trans
    ((sum_le_card_nsmul _ _ b (fun F hF => off_center_limit hb hc hq hp F
      (ht F hF))).trans (by simp [mul_comm]))
  have hs : (trimmed P 55).erase p ⊆ Y ∪ omitted P T p := by
    intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    by_cases h : x ∈ (T p).biUnion (onCubic P)
    · obtain ⟨F,hF,hh⟩ := mem_biUnion.mp h
      exact mem_union_left _ (mem_biUnion.mpr ⟨F,hF,mem_erase.mpr
        ⟨hne,mem_filter.mpr ⟨hx,(mem_filter.mp hh).2⟩⟩⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne,(mem_sdiff.mp hx).1⟩,h⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  have h₁ : P.card ≤ (trimmed P 55).card + (removed P 55).card := card_le_card_sdiff_add_card
  have h₂ : (trimmed P 55).card ≤ ((trimmed P 55).erase p).card + 1 := by
    by_cases h : p ∈ trimmed P 55
    · rw [card_erase_add_one h]
    rw [erase_eq_of_notMem h]
    omega
  omega

lemma external_cost {F : CubicForm} (hf : F.irred)
    (hp : p ∈ P \ onCubic P F) (ht : ∀ G ∈ T p, ZeroAt G p) :
    (onCubic P F).card ≤ 9*(T p).card + (omitted P T p).card := by
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  have hs : onCubic P F ⊆ (T p).biUnion (onCubic (onCubic P F)) ∪ omitted P T p := by
    intro q hq
    by_cases h : q ∈ (T p).biUnion (onCubic P)
    · obtain ⟨G,hG,hh⟩ := mem_biUnion.mp h
      exact mem_union_left _ (mem_biUnion.mpr ⟨G,hG,mem_filter.mpr ⟨hq,(mem_filter.mp hh).2⟩⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_erase.mpr
      ⟨fun e => hn (e ▸ hq),(mem_filter.mp hq).1⟩,h⟩)
  have he : ((T p).biUnion (onCubic (onCubic P F))).card ≤ 9*(T p).card :=
    card_biUnion_le.trans ((sum_le_card_nsmul _ _ 9 (fun G hG =>
      cubic_intersection hf (fun e => hn (mem_filter.mpr ⟨hp,e⟩)) (ht G hG) P)).trans
        (by simp [mul_comm]))
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right he _))

end Orchard
