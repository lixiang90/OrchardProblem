module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! The real affine plane. A spanned line occurs once, regardless of how many
pairs of points span it. We use ordered pairs throughout. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Orchard

abbrev Point := ℝ × ℝ
abbrev Flat := AffineSubspace ℝ Point
def joinPair (p : Point × Point) : Flat := line[ℝ, p.1, p.2]
def spanned (P : Finset Point) : Finset Flat := P.offDiag.image joinPair
def onLine (P : Finset Point) (l : Flat) := P.filter fun a => a ∈ l
def rich (P : Finset Point) (k : ℕ) := (spanned P).filter fun l => (onLine P l).card = k
def N (P : Finset Point) (k : ℕ) := (rich P k).card
def noncollinear (P : Finset Point) := 2 < P.card ∧
  ∀ l ∈ spanned P, (onLine P l).card < P.card

variable {P A : Finset Point} {l : Flat} {a b : Point}

@[simp] lemma mem_onLine : a ∈ onLine P l ↔ a ∈ P ∧ a ∈ l := mem_filter
@[simp] lemma mem_rich {k : ℕ} : l ∈ rich P k ↔ l ∈ spanned P ∧ (onLine P l).card = k :=
  mem_filter

lemma join_eq (hl : l ∈ spanned P) (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    joinPair (a,b) = l := by
  obtain ⟨p, _, rfl⟩ := mem_image.mp hl
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hne

lemma join_mem (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b) : joinPair (a,b) ∈ spanned P :=
  mem_image.mpr ⟨(a,b), mem_offDiag.mpr ⟨ha,hb,hne⟩, rfl⟩

lemma mem_spanned_of_two (hl : l ∈ spanned P) (h : 1 < (onLine A l).card) :
    l ∈ spanned A := by
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp h
  obtain ⟨ha,hal⟩ := mem_onLine.mp ha
  obtain ⟨hb,hbl⟩ := mem_onLine.mp hb
  exact (join_eq hl hal hbl ne) ▸ join_mem ha hb ne

lemma fiber_eq (hl : l ∈ spanned P) (A : Finset Point) :
    (A.offDiag.filter fun p => joinPair p = l) = (onLine A l).offDiag := by
  ext ⟨a,b⟩
  simp only [mem_filter,mem_offDiag,mem_onLine]
  constructor
  · rintro ⟨⟨ha,hb,ne⟩, rfl⟩
    exact ⟨⟨ha,left_mem_affineSpan_pair _ _ _⟩,⟨hb,right_mem_affineSpan_pair _ _ _⟩,ne⟩
  · rintro ⟨⟨ha,hal⟩,⟨hb,hbl⟩,ne⟩
    exact ⟨⟨ha,hb,ne⟩, join_eq hl hal hbl ne⟩

def weight (P : Finset Point) (l : Flat) := (onLine P l).offDiag.card

lemma weight_sum (A : Finset Point) {T : Finset Flat} (hT : T ⊆ spanned P) :
    ∑ l ∈ T, weight A l = (A.offDiag.filter fun p => joinPair p ∈ T).card := by
  rw [← sum_card_fiberwise_eq_card_filter A.offDiag T joinPair]
  exact sum_congr rfl fun l hl => congrArg card (fiber_eq (hT hl) A).symm

/-- Green–Tao (9.1), multiplied by two. -/
theorem pair_count (P : Finset Point) :
    ∑ l ∈ spanned P, weight P l = P.card * P.card - P.card := by
  rw [weight_sum P (Subset.refl _ : spanned P ⊆ spanned P),
    spanned, filter_true_of_mem (fun _ h => mem_image_of_mem joinPair h), offDiag_card]

lemma rich_sum (P : Finset Point) (k : ℕ) :
    ∑ l ∈ rich P k, weight P l = N P k * (k * k - k) := by
  apply sum_const_nat
  intro l hl
  rw [weight, offDiag_card, (mem_rich.mp hl).2]

lemma rich_pairs (P : Finset Point) (k : ℕ) :
    (P.offDiag.filter fun p => joinPair p ∈ rich P k).card = N P k * (k * k - k) := by
  exact (weight_sum (P := P) (T := rich P k) P (filter_subset _ _)).symm.trans (rich_sum P k)

theorem general_bound (P : Finset Point) :
    2 * N P 2 + 6 * N P 3 ≤ P.card * P.card - P.card := by
  have hd : Disjoint (rich P 2) (rich P 3) := by
    rw [disjoint_left]
    intro l h₂ h₃
    exact (by decide : (2 : ℕ) ≠ 3) ((mem_rich.mp h₂).2.symm.trans (mem_rich.mp h₃).2)
  have hs : rich P 2 ∪ rich P 3 ⊆ spanned P := union_subset (filter_subset _ _) (filter_subset _ _)
  have h := sum_le_sum_of_subset (f := weight P) hs
  rw [sum_union hd, rich_sum, rich_sum, pair_count] at h
  omega

/-- Finite version of the pair budget for any single non-triple line. -/
lemma one_line_bound (hl : l ∈ spanned P) (hk : (onLine P l).card ≠ 3) :
    weight P l + 6 * N P 3 ≤ P.card * P.card - P.card := by
  have hs : insert l (rich P 3) ⊆ spanned P := insert_subset hl (filter_subset _ _)
  have h := sum_le_sum_of_subset (f := weight P) hs
  rw [sum_insert (show l ∉ rich P 3 from fun h => hk (mem_rich.mp h).2), rich_sum,
    pair_count] at h
  omega

end Orchard
