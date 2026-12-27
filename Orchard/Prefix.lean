module

public import Orchard.ChartPaths

/-! Pruning by ordinary degrees in the branches without a clean edge. -/
@[expose] public section
noncomputable section
namespace Orchard.Gaps
open Finset
open scoped Classical
variable {P : Finset Point} {p q : Point} {l : Flat}

def visits (E : Finset Flat) (p : Point) := (E.filter (fun k => p ∈ k)).card

def repeated (P : Finset Point) (E : Finset Flat) := P.filter (fun p => 2 ≤ visits E p)

def isolated (P : Finset Point) (E : Finset Flat) :=
  E.filter fun k => ∀ p ∈ onLine P k, visits E p ≤ 1

lemma only_other (hu : ∀ k ∈ spanned P, (onLine P k).card ≤ 3)
    (hl : l ∈ rich P 2) (hp : p ∈ l) (hd : (linesAt P 2 p).card ≤ 1) :
    onlyTripleOff P l p := by
  intro k hk hpk ne
  have := Sweep.size hk
  have := hu k hk
  by_contra no
  exact ne (card_le_one.mp hd k
    (mem_filter.mpr ⟨mem_rich.mpr ⟨hk,by omega⟩,hpk⟩) l (mem_filter.mpr ⟨hl,hp⟩))

lemma three_limit (hn : P.card = 20) (ht : orchardNumber P.card < N P 3)
    (ho : N P 2 = 16) : ∀ k ∈ spanned P, (onLine P k).card ≤ 3 := by
  obtain ⟨hu,hv⟩ := twenty_refined hn ht
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at hv
  have e : N P 4 = 0 := by omega
  intro k hk
  by_contra! h
  have := hu k hk
  exact (card_pos.mpr (show (rich P 4).Nonempty from
    ⟨k,mem_rich.mpr ⟨hk,by omega⟩⟩)).ne' e

/-- E can be any prefix of the ordinary reversals, on either side.
Every isolated edge needs its own additional high-degree point. -/
theorem prefix_limit (hn : P.card = 20) (ht : orchardNumber P.card < N P 3)
    (ho : N P 2 = 16) (hc : cleanEdges P = ∅) (hq : q ∈ P)
    (hd : (linesAt P 2 q).card = 3)
    (E : Finset Flat) (he : E ⊆ rich P 2) (hno : ∀ k ∈ E, q ∉ k) :
    (repeated P E).card + (isolated P E).card ≤ 5 := by
  let M := (multipleOrdinary P).erase q
  have hm : q ∈ multipleOrdinary P := mem_filter.mpr ⟨hq,by omega⟩
  have hM : M.card ≤ 5 := by
    unfold M
    rw [card_erase_of_mem hm]
    have := (twenty_sixteen hn ht ho).1
    omega
  have pick (k) (hk : k ∈ isolated P E) :
      ∃ p ∈ onLine P k, p ∈ multipleOrdinary P := by
    have hl := he (mem_filter.mp hk).1
    by_contra! no
    have h : k ∈ cleanEdges P := by
      refine mem_filter.mpr ⟨hl,?_⟩
      intro p hp
      apply only_other (three_limit hn ht ho) hl (mem_onLine.mp hp).2
      by_contra! hd
      exact no p hp (mem_filter.mpr ⟨(mem_onLine.mp hp).1,hd⟩)
    exact notMem_empty _ (hc ▸ h)
  choose! f hf hg using pick
  have sub : repeated P E ⊆ M := by
    intro p hp
    obtain ⟨hp,hv⟩ := mem_filter.mp hp
    have ne : p ≠ q := by
      rintro rfl
      obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (E.filter (fun k => p ∈ k)).card from
        lt_of_lt_of_le (by decide : 0 < 2) hv)
      exact hno _ (mem_filter.mp hk).1 (mem_filter.mp hk).2
    exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hp,hv.trans (card_le_card (filter_subset_filter _ he))⟩⟩
  have hi : (isolated P E).card ≤ (M \ repeated P E).card := by
    apply card_le_card_of_injOn f
    · intro k hk
      obtain ⟨hs,hd⟩ := mem_filter.mp hk
      have h := (mem_onLine.mp (hf k hk)).2
      have ne : f k ≠ q := fun e => hno k hs (e ▸ h)
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,hg k hk⟩,fun r => ?_⟩
      have := hd _ (hf k hk)
      have := (mem_filter.mp r).2
      omega
    intro k hk j hj e
    have d := (mem_filter.mp hk).2 _ (hf k hk)
    unfold visits at d
    exact card_le_one.mp d k
      (mem_filter.mpr ⟨(mem_filter.mp hk).1,(mem_onLine.mp (hf k hk)).2⟩) j
      (mem_filter.mpr ⟨(mem_filter.mp hj).1,by rw [e]; exact (mem_onLine.mp (hf j hj)).2⟩)
  have := card_sdiff_add_card_eq_card sub
  omega

end Orchard.Gaps
