module

public import Orchard.Axes

/-! An ordinary line with no other exceptional line at either endpoint
forces a supply of ordinary lines in each of two disjoint sectors. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical
variable {P : Finset Point} {p q : Point} {l : Flat}

def onlyTripleOff (P : Finset Point) (l : Flat) (p : Point) : Prop :=
  ∀ k ∈ spanned P, p ∈ k → k ≠ l → (onLine P k).card = 3

namespace Gaps

lemma off_size (P : Finset Point) (l : Flat) :
    (off P l).card + (onLine P l).card = P.card := by
  have h : off P l = P \ onLine P l := by ext; simp only [off_mem,mem_sdiff,mem_onLine]; tauto
  rw [h,card_sdiff_add_card_eq_card (show onLine P l ⊆ P from filter_subset _ _)]

lemma section_full (hl : l ∈ rich P 2) (hp : p ∈ onLine P l) (hq : q ∈ onLine P l)
    (n : p ≠ q) {X Y : Point → ℝ} (F : Frame (off P l) X Y)
    (hx : ∀ a ∈ off P l, ∀ b ∈ off P l, X a = X b ↔ area p a b = 0)
    (hy : ∀ a ∈ off P l, ∀ b ∈ off P l, Y a = Y b ↔ area q a b = 0)
    {k : Flat} (hk : k ∈ sector (off P l) X Y ∨ k ∈ sector (off P l) X (fun a => -Y a)) :
    k ∈ (spanned P).erase l ∧ onLine (off P l) k = onLine P k := by
  have hs : k ∈ spanned (off P l) := hk.elim (fun h => (mem_filter.mp h).1)
    (fun h => (mem_filter.mp h).1)
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (Sweep.size hs)
  have hxy : X a ≠ X b ∧ Y a ≠ Y b := by
    rcases hk with h|h
    · have := sector_slope F h ha hb ne
      grind
    have := sector_slope F.neg h ha hb ne
    simp only [neg_lt_neg_iff] at this
    grind
  obtain ⟨ha,hak⟩ := mem_onLine.mp ha
  obtain ⟨hb,hbk⟩ := mem_onLine.mp hb
  have e := join_eq hs hak hbk ne
  have hno (x) (he : area x a b ≠ 0) : x ∉ k := by
    intro h
    rw [← e,mem_iff_area ne] at h
    apply he
    unfold area at *
    linarith
  have hpk := hno p (mt (hx a ha b hb).mpr hxy.1)
  have hqk := hno q (mt (hy a ha b hb).mpr hxy.2)
  have hw : onLine P l = {p,q} := by
    symm
    apply eq_of_subset_of_card_le (by simp [insert_subset_iff,hp,hq])
    rw [(mem_rich.mp hl).2,card_pair n]
  refine ⟨mem_erase.mpr ⟨fun eq => hpk (eq ▸ (mem_onLine.mp hp).2),
    e ▸ join_mem (off_mem.mp ha).1 (off_mem.mp hb).1 ne⟩,?_⟩
  ext x
  simp only [mem_onLine,off_mem]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  intro hl'
  have hh : x ∈ onLine P l := mem_onLine.mpr ⟨h.1,hl'⟩
  rw [hw,mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl
  · exact hpk h.2
  exact hqk h.2

def Split (P : Finset Point) (l : Flat) (A B : Finset Flat) : Prop :=
  ∃ X Y : Point → ℝ, Frame (off P l) X Y ∧ Paired X (off P l) ∧ Paired Y (off P l) ∧
    A = sector (off P l) X Y ∧ B = sector (off P l) X (fun a => -Y a)

theorem sectors (hl : l ∈ rich P 2) (hp : p ∈ onLine P l) (hq : q ∈ onLine P l)
    (n : p ≠ q) (h₁ : onlyTripleOff P l p) (h₂ : onlyTripleOff P l q)
    (hu : ∀ k ∈ spanned P, (onLine P k).card ≤ 4) :
    ∃ A B : Finset Flat, Split P l A B ∧ Disjoint A B ∧ A ∪ B ⊆ (spanned P).erase l ∧
      (∀ S ∈ ({A,B} : Finset (Finset Flat)),
        P.card ≤ 4 * (S ∩ rich P 2).card + 2 * (S ∩ rich P 4).card + 2) := by
  let Q := off P l
  have he := join_eq (mem_rich.mp hl).1 (mem_onLine.mp hp).2 (mem_onLine.mp hq).2 n
  obtain ⟨X,Y,F,hx,hy⟩ := coord (Q := Q) n (fun _ h => by rw [he]; exact (off_mem.mp h).2)
  have px := pairs_of_pencil (mem_onLine.mp hp).1 (mem_rich.mp hl).1 (mem_onLine.mp hp).2 h₁ hx
  have py := pairs_of_pencil (mem_onLine.mp hq).1 (mem_rich.mp hl).1 (mem_onLine.mp hq).2 h₂ hy
  let A := sector Q X Y
  let B := sector Q X (fun a => -Y a)
  have hw (k) (hk : k ∈ A ∪ B) := section_full hl hp hq n F hx hy (mem_union.mp hk)
  refine ⟨A,B,⟨X,Y,F,px,py,rfl,rfl⟩,opposite F,fun k hk => (hw k hk).1,?_⟩
  have bound (k) (hk : k ∈ A ∪ B) : (onLine Q k).card ≤ 4 := by
    rw [show onLine Q k = onLine P k from (hw k hk).2]
    exact hu k (mem_erase.mp (hw k hk).1).2
  have hb : Paired (fun a => -Y a) Q := by
    intro a ha
    simpa only [neg_inj] using py a ha
  intro S hs
  have hs' : S ⊆ A ∪ B := by
    simp only [mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl
    · exact subset_union_left
    exact subset_union_right
  have h : Q.card ≤ 2 * ∑ k ∈ S, cost (onLine Q k).card := by
    simp only [mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl
    · exact half F px py (fun _ h => bound _ (hs' h))
    exact half F.neg px hb (fun _ h => bound _ (hs' h))
  have sum : ∑ k ∈ S, cost (onLine Q k).card =
      2 * (S ∩ rich P 2).card + (S ∩ rich P 4).card := by
    have hh (k) (hk : k ∈ S) : cost (onLine Q k).card =
        2 * (if k ∈ rich P 2 then (1:ℕ) else 0) + (if k ∈ rich P 4 then 1 else 0) := by
      obtain ⟨ha,hb⟩ := hw k (hs' hk)
      have := (mem_erase.mp ha).2
      simp only [cost,show onLine Q k = onLine P k from hb,mem_rich,this,true_and]
      split_ifs <;> omega
    rw [sum_congr rfl hh,sum_add_distrib,← mul_sum,← card_filter,← card_filter,
      filter_mem_eq_inter,filter_mem_eq_inter]
  rw [sum] at h
  have hh := off_size P l
  change Q.card + (onLine P l).card = P.card at hh
  rw [(mem_rich.mp hl).2] at hh
  omega

lemma sector_cap {A B : Finset Flat} (hd : Disjoint A B)
    (hs : A ∪ B ⊆ (spanned P).erase l) (k : ℕ) :
    (A ∩ rich P k).card + (B ∩ rich P k).card ≤ ((rich P k).erase l).card := by
  rw [← card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)]
  apply card_le_card
  intro x hx
  rcases mem_union.mp hx with h|h
  · obtain ⟨ha,hk⟩ := mem_inter.mp h
    exact mem_erase.mpr ⟨(mem_erase.mp (hs (mem_union_left _ ha))).1,hk⟩
  obtain ⟨hb,hk⟩ := mem_inter.mp h
  exact mem_erase.mpr ⟨(mem_erase.mp (hs (mem_union_right _ hb))).1,hk⟩

end Gaps

end Orchard
