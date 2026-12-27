module

public import Orchard.Prefix

/-! When there is no clean edge, a degree-three point and any one of its
ordinary neighbours give two paths with thirteen ordinary reversals. -/
@[expose] public section
noncomputable section
namespace Orchard.Gaps
open Finset
open scoped Classical
variable {P : Finset Point} {p q : Point} {l : Flat}

def Centre (P : Finset Point) (q : Point) : Prop :=
  q ∈ P ∧ (linesAt P 2 q).card = 3 ∧
    ∀ k ∈ linesAt P 2 q, ∀ p ∈ onLine P k, p ≠ q → (linesAt P 2 p).card = 1

def SingleChart (P : Finset Point) (q : Point) (l : Flat) : Prop :=
  let Q := off P l
  ∃ X Y, Frame Q X Y ∧ Paired X Q ∧
    (∀ a ∈ Q, ∀ b ∈ Q, Y a = Y b ↔ area q a b = 0) ∧
    (∀ p ∈ onLine P l, p ≠ q → ∃ k : ℝ, k ≠ 0 ∧ ∀ a ∈ Q, ∀ b ∈ Q,
      Y a-Y b = k*area q a b/(area p q a * area p q b)) ∧
    PathFor Q X Y 0 ∧ PathFor Q X (fun a => -Y a) 0 ∧
    (sector Q X Y ∩ rich P 2).card + (sector Q X (fun a => -Y a) ∩ rich P 2).card = 13 ∧
    (∀ k ∈ sector Q X Y ∪ sector Q X (fun a => -Y a), q ∉ k ∧
      onLine Q k = onLine P k ∧ (onLine P k).card ≤ 3)

theorem single_paths (hn : P.card = 20) (ht : orchardNumber P.card < N P 3)
    (ho : N P 2 = 16) (centre : Centre P q) (hql : l ∈ linesAt P 2 q) :
    SingleChart P q l := by
  have hu := three_limit hn ht ho
  obtain ⟨hq',hd,nh⟩ := centre
  obtain ⟨hl,hql'⟩ := mem_filter.mp hql
  have hq := mem_onLine.mpr ⟨hq',hql'⟩
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < ((onLine P l).erase q).card by
    rw [card_erase_of_mem hq,(mem_rich.mp hl).2]; decide)
  obtain ⟨n,hp⟩ := mem_erase.mp hp
  have hd' := nh l hql p hp n
  have h₁ := only_other hu hl (mem_onLine.mp hp).2 hd'.le
  let Q := off P l
  have he := join_eq (mem_rich.mp hl).1 (mem_onLine.mp hp).2 (mem_onLine.mp hq).2 n
  obtain ⟨X,Y,F,hx,hy,hscale⟩ := coord_with_scale (Q := Q) n (fun _ h => by rw [he]; exact (off_mem.mp h).2)
  have px := pairs_of_pencil (mem_onLine.mp hp).1 (mem_rich.mp hl).1 (mem_onLine.mp hp).2 h₁ hx
  let A := sector Q X Y
  let B := sector Q X (fun a => -Y a)
  have hw (k) (hk : k ∈ A ∪ B) := section_full hl hp hq n F hx hy (mem_union.mp hk)
  have hfull (k) (hk : k ∈ A ∪ B) : q ∉ k ∧
      onLine Q k = onLine P k ∧ (onLine P k).card ≤ 3 := by
    obtain ⟨h,e⟩ := hw k hk
    refine ⟨?_,e,hu k (mem_erase.mp h).2⟩
    intro hqk
    have hq'' : q ∈ onLine Q k := by rw [e]; exact mem_onLine.mpr ⟨hq',hqk⟩
    exact (off_mem.mp (mem_onLine.mp hq'').1).2 hql'
  have bound (k) (hk : k ∈ A ∪ B) : (onLine Q k).card ≤ 4 := by
    obtain ⟨_,e,h⟩ := hfull k hk
    rw [e]
    omega
  refine ⟨X,Y,F,px,hy,?_,chart_path F px (fun k hk => bound k (mem_union_left _ hk))
    (fun _ _ _ _ => Nat.zero_le _),chart_path F.neg px
    (fun k hk => bound k (mem_union_right _ hk)) (fun _ _ _ _ => Nat.zero_le _),?_,hfull⟩
  · intro a ha na
    have sm : ((onLine P l).erase q).card ≤ 1 := by
      rw [card_erase_of_mem hq,(mem_rich.mp hl).2]
    have eq := card_le_one.mp sm a (mem_erase.mpr ⟨na,ha⟩) p (mem_erase.mpr ⟨n,hp⟩)
    rwa [eq]
  have dis : Disjoint A B := opposite F
  have eq : (A ∩ rich P 2) ∪ (B ∩ rich P 2) = rich P 2 \ linesAt P 2 q := by
    ext k
    rw [← union_inter_distrib_right,mem_inter,mem_sdiff]
    constructor
    · exact fun ⟨hk,h⟩ => ⟨h,fun hm => (hfull _ hk).1 (mem_filter.mp hm).2⟩
    rintro ⟨hk,h⟩
    have nq : q ∉ k := fun e => h (mem_filter.mpr ⟨hk,e⟩)
    have np : p ∉ k := by
      intro hpk
      have ne : k ≠ l := fun e => nq (e ▸ hql')
      have := h₁ _ (mem_rich.mp hk).1 hpk ne
      have := (mem_rich.mp hk).2
      omega
    exact ⟨into_sector hl hp hq n F hx hy (mem_rich.mp hk).1 np nq,hk⟩
  change (A ∩ rich P 2).card + (B ∩ rich P 2).card = 13
  rw [← card_union_of_disjoint (dis.mono inter_subset_left inter_subset_left),eq,
    card_sdiff_of_subset (show linesAt P 2 q ⊆ rich P 2 from filter_subset _ _),hd]
  unfold N at ho
  omega

theorem without_clean (hn : P.card = 20) (ht : orchardNumber P.card < N P 3)
    (hc : cleanEdges P = ∅) :
    N P 2 = 16 ∧ ∃ q, Centre P q ∧
      (∀ l ∈ linesAt P 2 q, SingleChart P q l) ∧
      ∀ E ⊆ rich P 2, (∀ k ∈ E, q ∉ k) →
        (repeated P E).card + (isolated P E).card ≤ 5 := by
  obtain ⟨hu,hv⟩ := twenty_refined hn ht
  have h := clean_count (P := P) (by omega) hu
  rw [hc,card_empty] at h
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at hv
  have ho : N P 2 = 16 := by omega
  obtain ⟨q,hq⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (twenty_centres hn ht ho hc))
  obtain ⟨hq,hd,nh⟩ := mem_filter.mp hq
  exact ⟨ho,q,⟨hq,hd,nh⟩,fun _ hl => single_paths hn ht ho ⟨hq,hd,nh⟩ hl,
    prefix_limit hn ht ho hc hq hd⟩

end Orchard.Gaps
