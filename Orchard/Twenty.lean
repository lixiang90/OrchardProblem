module

public import Orchard.Sparse
public import Orchard.Small

/-! A parity obstruction and the remaining line counts at the first
unsettled size. These are necessary conditions, not existence claims. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical
variable {P : Finset Point}

lemma even_incidence (hn : P.card % 2 = 0) :
    P.card ≤ ∑ l ∈ exceptions P, (onLine P l).card := by
  suffices P ⊆ (exceptions P).biUnion (onLine P) from
    (card_le_card this).trans card_biUnion_le
  intro p hp
  by_contra h
  let T := (rich P 3).filter fun l => p ∈ l
  let U (l) := (onLine P l).erase p
  have he : T.biUnion U = P.erase p := by
    ext q
    constructor
    · intro hq
      obtain ⟨_,_,hu⟩ := mem_biUnion.mp hq
      obtain ⟨ne,hh⟩ := mem_erase.mp hu
      exact mem_erase.mpr ⟨ne,(mem_onLine.mp hh).1⟩
    intro hq
    obtain ⟨ne,hq⟩ := mem_erase.mp hq
    have ht : joinPair (p,q) ∈ rich P 3 := by_contra fun he =>
      h (mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨join_mem hp hq ne.symm,he⟩,
        mem_onLine.mpr ⟨hp,left_mem_affineSpan_pair _ _ _⟩⟩)
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨ht,left_mem_affineSpan_pair _ _ _⟩,
      mem_erase.mpr ⟨ne,mem_onLine.mpr ⟨hq,right_mem_affineSpan_pair _ _ _⟩⟩⟩
  have hj (l) (hl : l ∈ T) : (U l).card = 2 := by
    obtain ⟨hl,hp'⟩ := mem_filter.mp hl
    unfold U
    rw [card_erase_of_mem (mem_onLine.mpr ⟨hp,hp'⟩),(mem_rich.mp hl).2]
  have hc := congrArg card he
  rw [card_biUnion,sum_const_nat hj,card_erase_of_mem hp] at hc
  · have := card_pos.mpr ⟨p,hp⟩
    omega
  intro l hl k hk ne
  apply disjoint_left.mpr
  intro q hq hq'
  obtain ⟨hl,hpl⟩ := mem_filter.mp hl
  obtain ⟨hk,hpk⟩ := mem_filter.mp hk
  obtain ⟨n,hlq⟩ := mem_erase.mp hq
  exact ne ((join_eq (mem_rich.mp hl).1 (mem_onLine.mp hlq).2 hpl n).symm.trans
    (join_eq (mem_rich.mp hk).1 (mem_onLine.mp (mem_erase.mp hq').2).2 hpk n))

def excess (P : Finset Point) (l : Flat) := weight P l - (onLine P l).card

lemma even_excess (hn : P.card % 2 = 0) :
    (∑ l ∈ exceptions P, excess P l) + 6*N P 3 + 2*P.card ≤ P.card*P.card := by
  have h := sum_sdiff (show rich P 3 ⊆ spanned P from filter_subset _ _)
    (f := weight P)
  rw [rich_sum,pair_count] at h
  have he : (∑ l ∈ exceptions P, excess P l) +
      (∑ l ∈ exceptions P, (onLine P l).card) = ∑ l ∈ exceptions P, weight P l := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro l hl
    apply Nat.sub_add_cancel
    have := Nat.mul_le_mul_right (onLine P l).card (Sweep.size (mem_sdiff.mp hl).1)
    rw [weight,offDiag_card]
    omega
  have := even_incidence hn
  have : P.card ≤ P.card*P.card := by nlinarith
  unfold exceptions at *
  omega

theorem twenty_cases (hn : P.card = 20) (ht : orchardNumber P.card < N P 3) :
    (∀ l ∈ spanned P, (onLine P l).card ≤ 4) ∧
    ((N P 2, N P 3, N P 4) ∈ ({(16,58,0),(13,59,0),(10,60,0),(10,58,1)} :
      Finset (ℕ × ℕ × ℕ))) := by
  have h := even_excess (P := P) (by omega)
  rw [hn] at h ht
  have hu : (∑ l ∈ exceptions P, excess P l) ≤ 12 := by
    rw [show orchardNumber 20 = 57 by decide] at ht
    omega
  have hb (l) (hl : l ∈ spanned P) : (onLine P l).card ≤ 4 := by
    by_contra! hh
    have he : l ∈ exceptions P :=
      mem_sdiff.mpr ⟨hl,fun h => by have := (mem_rich.mp h).2; omega⟩
    have hi := (single_le_sum (f := excess P) (fun _ _ => Nat.zero_le _) he).trans hu
    rw [excess,weight,offDiag_card] at hi
    have := Nat.mul_le_mul_right (onLine P l).card hh
    omega
  have hf : N P 4 * 8 ≤ ∑ l ∈ exceptions P, excess P l := by
    have hs : rich P 4 ⊆ exceptions P := fun l hl => mem_sdiff.mpr
      ⟨(mem_rich.mp hl).1,fun h => by have := (mem_rich.mp h).2; have := (mem_rich.mp hl).2; omega⟩
    have hi := sum_le_sum_of_subset (f := excess P) hs
    rw [sum_const_nat (m := 8) (fun l hl => by
      rw [excess,weight,offDiag_card,(mem_rich.mp hl).2])] at hi
    exact hi
  have he : exceptions P = rich P 2 ∪ rich P 4 := by
    ext l
    simp only [exceptions,mem_union,mem_sdiff,mem_rich]
    by_cases h : l ∈ spanned P
    · have := Sweep.size h
      have := hb _ h
      simp only [h,true_and]
      omega
    simp [h]
  have hd : Disjoint (rich P 2) (rich P 4) := disjoint_left.mpr fun _ hl hh =>
    by have := (mem_rich.mp hl).2; have := (mem_rich.mp hh).2; omega
  have eq := sum_sdiff (show rich P 3 ⊆ spanned P from filter_subset _ _) (f := weight P)
  unfold exceptions at he
  rw [he,sum_union hd,rich_sum,rich_sum,rich_sum,pair_count,hn] at eq
  rw [show orchardNumber 20 = 57 by decide] at ht
  refine ⟨hb,?_⟩
  simp only [mem_insert,mem_singleton,Prod.mk.injEq]
  omega

end Orchard
