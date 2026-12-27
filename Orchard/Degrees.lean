module

public import Orchard.Matching

/-! Count ordinary lines at whose endpoints all other lines are triples.
For n divisible by four their two sectors rule out a perfect matching. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical

variable {P : Finset Point} {p : Point} {l : Flat}

def linesAt (P : Finset Point) (k : ℕ) (p : Point) := (rich P k).filter fun l => p ∈ l

lemma sum_linesAt (P : Finset Point) (k : ℕ) :
    ∑ p ∈ P, (linesAt P k p).card = k * N P k := by
  unfold linesAt
  simp_rw [card_filter]
  rw [sum_comm]
  simp_rw [← card_filter]
  change ∑ x ∈ rich P k, (onLine P x).card = k * N P k
  rw [sum_const_nat (m := k) (fun l hl => (mem_rich.mp hl).2),mul_comm]
  rfl

lemma point_total (hp : p ∈ P) (hu : ∀ k ∈ spanned P, (onLine P k).card ≤ 4) :
    (linesAt P 2 p).card + 2*(linesAt P 3 p).card + 3*(linesAt P 4 p).card + 1 =
      P.card := by
  let S := (spanned P).filter fun l => p ∈ l
  let j (a : Point) := joinPair (p,a)
  have maps : Set.MapsTo j ↑(P.erase p) ↑S := by
    intro a ha
    obtain ⟨n,h⟩ := mem_erase.mp ha
    exact mem_filter.mpr ⟨join_mem hp h n.symm,left_mem_affineSpan_pair _ _ _⟩
  have hh (l) (hl : l ∈ S) :
      ((P.erase p).filter fun a => j a = l).card =
        (if (onLine P l).card = 2 then 1 else 0) +
        2*(if (onLine P l).card = 3 then 1 else 0) +
        3*(if (onLine P l).card = 4 then 1 else 0) := by
    obtain ⟨hs,hpl⟩ := mem_filter.mp hl
    have he : ((P.erase p).filter fun a => j a = l) = (onLine P l).erase p := by
      ext a
      simp only [mem_filter,mem_erase,mem_onLine]
      constructor
      · rintro ⟨⟨n,h⟩,rfl⟩
        exact ⟨n,h,right_mem_affineSpan_pair _ _ _⟩
      rintro ⟨n,h,h'⟩
      exact ⟨⟨n,h⟩,join_eq hs hpl h' n.symm⟩
    rw [he,card_erase_of_mem (mem_onLine.mpr ⟨hp,hpl⟩)]
    have := Sweep.size hs
    have := hu l hs
    split_ifs <;> omega
  have he := sum_congr rfl hh
  have ht (k) : (S.filter fun l => (onLine P l).card = k) = linesAt P k p := by
    ext
    simp only [S,linesAt,mem_filter,mem_rich]
    tauto
  rw [← card_eq_sum_card_fiberwise maps,card_erase_of_mem hp,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,← card_filter,← card_filter,← card_filter,ht,ht,ht] at he
  have := card_pos.mpr ⟨p,hp⟩
  omega

def cleanEdges (P : Finset Point) :=
  (rich P 2).filter fun l => ∀ p ∈ onLine P l, onlyTripleOff P l p

lemma clean_count (hn : P.card % 2 = 0) (hu : ∀ k ∈ spanned P, (onLine P k).card ≤ 4) :
    3 * P.card ≤ 2*(cleanEdges P).card + 4*N P 2 + 12*N P 4 := by
  let S (p) := (linesAt P 2 p).filter fun l => ¬onlyTripleOff P l p
  have cap (p) (hp : p ∈ P) :
      2*(S p).card + 3 ≤ 3*(linesAt P 2 p).card + 3*(linesAt P 4 p).card := by
    have hi : (S p).card ≤ (linesAt P 2 p).card := card_filter_le _ _
    have h := point_total hp hu
    by_cases he : (S p).card = 0
    · omega
    obtain ⟨l,hl⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
    obtain ⟨hl,hb⟩ := mem_filter.mp hl
    unfold onlyTripleOff at hb
    push Not at hb
    obtain ⟨k,hk,hpk,n,h₃⟩ := hb
    have := Sweep.size hk
    have := hu k hk
    by_cases h₂ : (onLine P k).card = 2
    · have hm : k ∈ linesAt P 2 p := mem_filter.mpr ⟨mem_rich.mpr ⟨hk,h₂⟩,hpk⟩
      have := one_lt_card.mpr ⟨k,hm,l,hl,n⟩
      omega
    have hm : k ∈ linesAt P 4 p := mem_filter.mpr ⟨mem_rich.mpr ⟨hk,by omega⟩,hpk⟩
    have := card_pos.mpr ⟨k,hm⟩
    omega
  have hh := sum_le_sum cap
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_const,smul_eq_mul,
    sum_linesAt,sum_linesAt] at hh
  have hs : rich P 2 ⊆ cleanEdges P ∪ P.biUnion S := by
    intro l hl
    by_cases h : ∀ p ∈ onLine P l, onlyTripleOff P l p
    · exact mem_union_left _ (mem_filter.mpr ⟨hl,h⟩)
    push Not at h
    obtain ⟨p,hp,h⟩ := h
    obtain ⟨hp,hl'⟩ := mem_onLine.mp hp
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr
      ⟨mem_filter.mpr ⟨hl,hl'⟩,h⟩⟩)
  have hb : N P 2 ≤ (cleanEdges P).card + ∑ p ∈ P, (S p).card :=
    (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  omega

lemma clean_sectors (hl : l ∈ cleanEdges P) (hu : ∀ k ∈ spanned P, (onLine P k).card ≤ 4) :
    ∃ A B : Finset Flat, Gaps.Split P l A B ∧ Disjoint A B ∧ A ∪ B ⊆ (spanned P).erase l ∧
      (∀ S ∈ ({A,B} : Finset (Finset Flat)),
        P.card ≤ 4 * (S ∩ rich P 2).card + 2 * (S ∩ rich P 4).card + 2) := by
  obtain ⟨h,h'⟩ := mem_filter.mp hl
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp
    (show 1 < (onLine P l).card by rw [(mem_rich.mp h).2]; decide)
  exact Gaps.sectors h ha hb ne (h' a ha) (h' b hb) hu

/-- For a multiple of four points with at most three collinear, the
ordinary lines cannot be a perfect matching. -/
theorem ordinary_four_mul (hn : P.card % 4 = 0) (hp : 0 < P.card)
    (hu : ∀ k ∈ spanned P, (onLine P k).card ≤ 3) :
    P.card + 2 ≤ 2 * N P 2 := by
  have h₄ (k) (hk : k ∈ spanned P) : (onLine P k).card ≤ 4 := (hu k hk).trans (by decide)
  have he : rich P 4 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨hk,e⟩ := mem_rich.mp hk
    have := hu k hk
    omega
  have h0 : N P 4 = 0 := by rw [N,he,card_empty]
  by_contra! h
  have := clean_count (P := P) (by omega) h₄
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (cleanEdges P).card by omega)
  obtain ⟨A,B,_,hd,hs,hb⟩ := clean_sectors hl h₄
  have hc := Gaps.sector_cap hd hs 2
  rw [card_erase_of_mem (mem_filter.mp hl).1] at hc
  have h₁ := hb A (by simp)
  have h₂ := hb B (by simp)
  rw [he,inter_empty,card_empty] at h₁ h₂
  unfold N at h
  omega

theorem twenty_refined (hn : P.card = 20) (ht : orchardNumber P.card < N P 3) :
    (∀ l ∈ spanned P, (onLine P l).card ≤ 4) ∧
    ((N P 2, N P 3, N P 4) ∈ ({(16,58,0),(13,59,0),(10,58,1)} :
      Finset (ℕ × ℕ × ℕ))) := by
  obtain ⟨hu,hv⟩ := twenty_cases hn ht
  refine ⟨hu,?_⟩
  have h₃ (he : N P 4 = 0) : P.card + 2 ≤ 2 * N P 2 := by
    apply ordinary_four_mul (by omega) (by omega)
    intro l hl
    have := hu l hl
    by_contra! h
    exact (card_pos.mpr (show (rich P 4).Nonempty from
      ⟨l,mem_rich.mpr ⟨hl,by omega⟩⟩)).ne' he
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at hv ⊢
  omega

theorem twenty_upper (hn : P.card = 20) : N P 3 ≤ 59 := by
  by_contra! h
  have hv := (twenty_refined hn (by rw [hn,show orchardNumber 20 = 57 by decide]; omega)).2
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at hv
  omega


/-- Structural restrictions on both remaining cases with at most 13
ordinary lines. The two sets are actual sectors of the pencil sweep. -/
theorem twenty_split (hn : P.card = 20) (ht : orchardNumber P.card < N P 3)
    (ho : N P 2 ≤ 13) :
    4 ≤ (cleanEdges P).card ∧ ∀ l ∈ cleanEdges P,
      ∃ A B : Finset Flat, Gaps.Split P l A B ∧ Disjoint A B ∧
        (∀ S ∈ ({A,B} : Finset (Finset Flat)),
          let i := (S ∩ rich P 2).card
          let j := (S ∩ rich P 4).card
          (N P 3 = 59 ∧ 5 ≤ i ∧ i ≤ 7 ∧ j = 0) ∨
          (N P 3 = 58 ∧ i+j = 5 ∧ j ≤ 1)) ∧
        (N P 4 = 1 → (A ∩ rich P 4).card + (B ∩ rich P 4).card = 1) := by
  obtain ⟨hu,hv⟩ := twenty_refined hn ht
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at hv
  have := clean_count (P := P) (by omega) hu
  refine ⟨by omega,?_⟩
  intro l hl
  obtain ⟨A,B,he,hd,hs,hb⟩ := clean_sectors hl hu
  have h₂ := Gaps.sector_cap hd hs 2
  have h₄ := (Gaps.sector_cap hd hs 4).trans (card_le_card (erase_subset _ _))
  rw [card_erase_of_mem (mem_filter.mp hl).1] at h₂
  have ha := hb A (by simp)
  have hb' := hb B (by simp)
  unfold N at hv ho
  refine ⟨A,B,he,hd,?_,?_⟩
  · intro S hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl|rfl <;> dsimp only [N] <;> omega
  unfold N
  omega

def multipleOrdinary (P : Finset Point) :=
  P.filter fun p => 2 ≤ (linesAt P 2 p).card

/-- The leave graph on 20 points with 16 ordinary lines has at most six
vertices of degree > 1. If it has no isolated edge it has at least four. -/
theorem twenty_sixteen (hn : P.card = 20) (ht : orchardNumber P.card < N P 3)
    (ho : N P 2 = 16) :
    (multipleOrdinary P).card ≤ 6 ∧
      4 ≤ (multipleOrdinary P).card + (cleanEdges P).card := by
  obtain ⟨hu,hv⟩ := twenty_refined hn ht
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at hv
  have he : N P 4 = 0 := by omega
  have h₀ (p) : (linesAt P 4 p).card = 0 :=
    Nat.eq_zero_of_le_zero ((card_filter_le _ _).trans he.le)
  have h₁ (p) (hp : p ∈ P) :
      2*(if p ∈ multipleOrdinary P then (1:ℕ) else 0) + 1 ≤ (linesAt P 2 p).card := by
    have := point_total hp hu
    rw [h₀] at this
    simp only [multipleOrdinary,mem_filter,hp,true_and]
    split <;> omega
  have ha := sum_le_sum h₁
  have hs : multipleOrdinary P ⊆ P := filter_subset _ _
  rw [sum_add_distrib,← mul_sum,← card_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,
    sum_const,smul_eq_mul,sum_linesAt] at ha
  let T := P \ multipleOrdinary P
  have hsize : T.card + (multipleOrdinary P).card = P.card := card_sdiff_add_card_eq_card hs
  have hc (p) (hp : p ∈ T) : (linesAt P 2 p).card = 1 := by
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    have := h₁ p h
    simp only [multipleOrdinary,mem_filter,h,true_and] at h'
    omega
  have hb : T.card ≤ (cleanEdges P).card + N P 2 := by
    let F (l : Flat) := onLine T l
    have hi (l) (hl : l ∈ rich P 2) :
        (F l).card ≤ (if l ∈ cleanEdges P then (1:ℕ) else 0) + 1 := by
      have sub : F l ⊆ onLine P l := fun _ h => mem_onLine.mpr
        ⟨(mem_sdiff.mp (mem_onLine.mp h).1).1,(mem_onLine.mp h).2⟩
      have hlen := (mem_rich.mp hl).2
      have hl' := card_le_card sub
      by_cases hh : 2 ≤ (F l).card
      · have eq := eq_of_subset_of_card_le sub (by omega)
        have hw : l ∈ cleanEdges P := by
          refine mem_filter.mpr ⟨hl,?_⟩
          intro p hp k hk hpk ne
          have hq := hu k hk
          have hn := Sweep.size hk
          have hm := hc p (mem_onLine.mp (show p ∈ F l from eq.symm ▸ hp)).1
          by_contra! h
          by_cases h' : (onLine P k).card = 2
          · have hk' : k ∈ linesAt P 2 p := mem_filter.mpr ⟨mem_rich.mpr ⟨hk,h'⟩,hpk⟩
            exact ne (card_le_one.mp hm.le k hk' l (mem_filter.mpr ⟨hl,(mem_onLine.mp hp).2⟩))
          exact (card_pos.mpr (show (rich P 4).Nonempty from
            ⟨k,mem_rich.mpr ⟨hk,by omega⟩⟩)).ne' he
        rw [ite_eq_left hw]
        omega
      split <;> omega
    have hh := sum_le_sum hi
    rw [sum_add_distrib,← card_filter,filter_mem_eq_inter,
        inter_eq_right.mpr (show cleanEdges P ⊆ rich P 2 from filter_subset _ _),
        sum_const,smul_eq_mul,mul_one] at hh
    have hsub : T ⊆ (rich P 2).biUnion F := by
      intro p hp
      obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (linesAt P 2 p).card by rw [hc p hp]; decide)
      exact mem_biUnion.mpr ⟨l,(mem_filter.mp hl).1,mem_onLine.mpr ⟨hp,(mem_filter.mp hl).2⟩⟩
    exact (card_le_card hsub).trans (card_biUnion_le.trans hh)
  omega

end Orchard
