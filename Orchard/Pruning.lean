module

public import Orchard.LeanCover

/-! Near an extremum, many long lines cannot coexist. Remove their points
once for the whole configuration, before summing over the covering cubics. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical
variable {P : Finset Point} {k r : ℕ}

def LongLines (P : Finset Point) (r : ℕ) : Finset Flat :=
  (exceptions P).filter fun l => r < (onLine P l).card

def removed (P : Finset Point) (r : ℕ) := (LongLines P r).biUnion (onLine P)
def trimmed (P : Finset Point) (r : ℕ) := P \ removed P r

lemma removed_limit (h : Competitive P) (r : ℕ) : r*(removed P r).card + 1 ≤ 2*P.card := by
  have he : ∀ l ∈ LongLines P r, r*(onLine P l).card ≤ weight P l := by
    intro l hl
    have lt := (mem_filter.mp hl).2
    have hh := Nat.mul_le_mul_right (onLine P l).card (show r+1 ≤ (onLine P l).card from lt)
    rw [weight,offDiag_card]
    rw [Nat.add_mul,one_mul] at hh
    omega
  have ht := (sum_le_sum he).trans (sum_le_sum_of_subset
    (filter_subset _ (exceptions P)))
  rw [← mul_sum] at ht
  exact (Nat.add_le_add_right ((Nat.mul_le_mul_left _ card_biUnion_le).trans ht) 1).trans h.budget

lemma trimmed_limit (hr : 3 ≤ r) {l : Flat} (hl : IsLine l) :
    (onLine (trimmed P r) l).card ≤ r := by
  by_contra! h
  obtain ⟨a,b,ne,rfl⟩ := hl
  have hs : joinPair (a,b) ∈ spanned ({a,b} : Finset Point) := join_mem (by simp) (by simp) ne
  have hsub : onLine (trimmed P r) (joinPair (a,b)) ⊆ onLine P (joinPair (a,b)) :=
    fun _ hx => mem_onLine.mpr ⟨(mem_sdiff.mp (mem_onLine.mp hx).1).1,(mem_onLine.mp hx).2⟩
  have ht := h.trans_le (card_le_card hsub)
  have hl := mem_spanned_of_two hs (by omega : 1 < (onLine P (joinPair (a,b))).card)
  have hm : joinPair (a,b) ∈ LongLines P r := by
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hl,?_⟩,ht⟩
    intro he
    have := (mem_rich.mp he).2
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (lt_trans (by omega : 0 < r) h)
  exact (mem_sdiff.mp (mem_onLine.mp hx).1).2 (mem_biUnion.mpr ⟨_,hm,hsub hx⟩)

lemma trimmed_cubic (hk : 1 ≤ k) (hc : ∀ F : CubicForm, F.irred →
      (onCubic P F).card < 9*k+12) (hq : ∀ D : Conic, (onConic P D).card < 6*k+12)
    (F : CubicForm) : (onCubic (trimmed P (3*k)) F).card ≤ 9*k+11 := by
  let S := trimmed P (3*k)
  have ht (l) (hl : IsLine l) : (onLine S l).card ≤ 3*k := trimmed_limit (by omega) hl
  rcases cubic_classify F with h|⟨l,D,hl,he⟩|⟨l,m,j,hl,hm,hj,he⟩
  · have hs : onCubic S F ⊆ onCubic P F := fun _ hx => mem_filter.mpr
      ⟨(mem_sdiff.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
    exact (card_le_card hs).trans (Nat.le_of_lt_succ (hc F h))
  · have hs : onCubic S F ⊆ onLine S l ∪ onConic P D := by
      intro x hx
      obtain ⟨hp,hx⟩ := mem_filter.mp hx
      rcases he x hx with h|h
      · exact mem_union_left _ (mem_onLine.mpr ⟨hp,h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
    exact (card_le_card hs).trans ((card_union_le _ _).trans
      (by have := ht l hl; have := hq D; omega))
  have hs : onCubic S F ⊆ onLine S l ∪ onLine S m ∪ onLine S j := by
    intro x hx
    obtain ⟨hp,hx⟩ := mem_filter.mp hx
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

lemma dominant_component (h : Competitive P) (hs : CoverBudget P k)
    (hk : 50 ≤ k) (hn : (9*k+18)*k ≤ P.card) :
    (∃ F : CubicForm, F.irred ∧ 9*k+12 ≤ (onCubic P F).card) ∨
    ∃ D : Conic, 6*k+12 ≤ (onConic P D).card := by
  by_contra! no
  obtain ⟨U,hu,hb⟩ := hs
  obtain ⟨p,hp,hmin⟩ := exists_min_image P (fun p => (U p).card)
    (card_pos.mp (lt_of_lt_of_le (by decide) h.1))
  have ht : (U p).card ≤ k := by
    have hh := (sum_le_sum hmin).trans hb
    rw [sum_const,smul_eq_mul,mul_comm k] at hh
    exact le_of_mul_le_mul_left hh (card_pos.mpr ⟨p,hp⟩)
  let S := trimmed P (3*k)
  have hi : S ⊆ insert p ((U p).biUnion (onCubic S)) := by
    intro x hx
    by_cases n : x = p
    · exact mem_insert.mpr (.inl n)
    obtain ⟨F,hF,hh⟩ := mem_biUnion.mp
      ((hu p hp).subset (mem_erase.mpr ⟨n,(mem_sdiff.mp hx).1⟩))
    exact mem_insert.mpr (.inr (mem_biUnion.mpr
      ⟨F,hF,mem_filter.mpr ⟨hx,(mem_filter.mp hh).2⟩⟩))
  have hc : ((U p).biUnion (onCubic S)).card ≤ k*(9*k+11) := by
    apply card_biUnion_le.trans
    have he := sum_le_card_nsmul (U p) (fun F => (onCubic S F).card) (9*k+11)
      (fun F _ => trimmed_cubic (by omega) no.1 no.2 F)
    rw [smul_eq_mul] at he
    exact he.trans (Nat.mul_le_mul_right _ ht)
  have hu' := (card_le_card hi).trans (card_insert_le _ _)
  have he : P.card ≤ S.card + (removed P (3*k)).card := card_le_card_sdiff_add_card
  have hh : P.card ≤ (9*k+11)*k + 1 + (removed P (3*k)).card := by
    rw [mul_comm k] at hc
    omega
  have h₁ := Nat.mul_le_mul_left (3*k) hh
  have h₂ := Nat.mul_le_mul_left (3*k-2) hn
  rw [Nat.sub_mul,Nat.sub_mul] at h₂
  have h₃ := removed_limit h (3*k)
  nlinarith only [h₁,h₂,h₃,hk,Nat.mul_le_mul_left k hk,Nat.sub_add_cancel
    (show 2*P.card ≤ 3*k*P.card from Nat.mul_le_mul_right _ (by omega)),
    Nat.sub_add_cancel (show 2*((9*k+18)*k) ≤ 3*k*((9*k+18)*k) from
      Nat.mul_le_mul_right _ (by omega))]

end Orchard
