module

public import Orchard.PolygonFacts
public import Mathlib.Algebra.Order.Floor.Semifield

/-! Recover the geometric form of extremisers without any qualitative
stability constants. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Orchard

variable {G : Type} [AddCommGroup G] {P A : Finset Point}

lemma small_error_closed (B : Finset G) (hm : 51 ≤ B.card)
    (he : (errors B).card ≤ 10) :
    ∀ x ∈ B, ∀ y ∈ B, third x y ∈ B := by
  intro x hx y hy
  by_contra hn
  have h := missing_matching B ({x} : Finset G) (fun _ => x) (fun _ => y) 1
    (by rw [coe_singleton]; exact Set.injOn_singleton _ _) (by rw [coe_singleton]; exact Set.injOn_singleton _ _)
    (fun _ _ => hx) (fun _ _ => hy) (fun _ _ => hn)
    (fun _ => (card_filter_le _ _).trans (by simp))
  rw [card_singleton] at h
  omega

/-- Equality leaves neither exterior points nor missing group sums. -/
theorem rigidity (ha : A ⊆ P) (C : Chords A G)
    (tors : TorsionBounds C.labels) (pencils : ∀ p ∈ P \ A, C.Pencil p)
    (hm : 60 * (P \ A).card + 51 ≤ A.card)
    (hr : orchardNumber P.card ≤ N P 3) :
    A = P ∧ (∀ x ∈ C.labels, ∀ y ∈ C.labels, third x y ∈ C.labels) := by
  have eq := card_sdiff_add_card_eq_card ha
  have ht := C.bound tors (by omega)
  have hs := sum_le_sum (s := P \ A) fun p hp =>
    C.pencil_bound (mem_sdiff.mp hp).2 (pencils p hp)
  rw [← mul_sum,sum_const,smul_eq_mul] at hs
  have h : 12 * (∑ p ∈ P \ A, (through A p).card) ≤
      (errors C.labels).card + 72*(P \ A).card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < A.card by omega)
    nlinarith only [hs,Nat.mul_le_mul_right (errors C.labels).card
      (show 60*(P \ A).card ≤ A.card by omega)]
  have hb := mixed_bound ha
  have hl := floor_lower (show 3 ≤ P.card by omega) hr
  have hzero : (P \ A).card = 0 := by
    by_contra! hh
    have hl' := hl
    rw [← eq] at hl'
    have he : 10*(P \ A).card + 90 ≤ 4*A.card := by omega
    have hu := Nat.mul_le_mul_right (P \ A).card he
    nlinarith only [ht,h,hb,hl',hu,show 1 ≤ (P \ A).card by omega]
  have e := eq_of_subset_of_card_le ha (by omega)
  exact ⟨e,small_error_closed _ (by rw [C.size]; omega)
    (by rw [← e] at hl; omega)⟩

lemma coset_of_closed (B : Finset G) (hne : B.Nonempty)
    (h : ∀ x ∈ B, ∀ y ∈ B, third x y ∈ B) :
    ∃ (H : AddSubgroup G) (g : G), (H : Set G).Finite ∧ g+g+g ∈ H ∧
      ∀ a, a ∈ B ↔ a-g ∈ H := by
  obtain ⟨g,hg⟩ := hne
  let H : AddSubgroup G :=
    { carrier := {x | x+g ∈ B}
      zero_mem' := by simpa
      add_mem' := by
        intro a b ha hb
        change a+b+g ∈ B
        have he : a+b+g = third (third (a+g) (b+g)) g := by unfold third; abel
        rw [he]
        exact h _ (h _ ha _ hb) _ hg
      neg_mem' := by
        intro a ha
        change -a+g ∈ B
        have he : -a+g = third (a+g) (third g g) := by unfold third; abel
        rw [he]
        exact h _ ha _ (h _ hg _ hg) }
  refine ⟨H,g,?_,?_,?_⟩
  · apply (B.image (· - g)).finite_toSet.subset
    intro x hx
    exact mem_image.mpr ⟨x+g,hx,add_sub_cancel_right x g⟩
  · change g+g+g+g ∈ B
    have he : g+g+g+g = third (third g g) (third g g) := by unfold third; abel
    rw [he]
    exact h _ (h _ hg _ hg) _ (h _ hg _ hg)
  · intro a
    change a ∈ B ↔ a-g+g ∈ B
    rw [sub_add_cancel]

private lemma conic_error (n : ℕ) : 2 * (n / 2 + 2^76) ≤ n + 2^88 := by
  norm_num
  omega

lemma large_cubic (s : IntermediateStructure) (hn : n₀ ≤ P.card)
    (ht : orchardNumber P.card ≤ N P 3) : AlmostCubic P (2^75) := by
  have h : 2^134 ≤ P.card := hn
  norm_num at h
  obtain ⟨ho,hw⟩ := counter_budget (by omega : 3 ≤ P.card) ht
  have no : ¬ CoverCase P := by
    rintro ⟨T,hT,hc,hb⟩
    have hu := small_cover hn hw hT hc
    norm_num at hb
    omega
  rcases s P ho with h|h|h
  · exact h
  · exact False.elim (no (cover_data h le_rfl (conic_error _)))
  · exact False.elim (no (cover_data h (by norm_num) (by norm_num)))

/-- The extremal configuration described at the end of §9. -/
theorem extremal_coset_of_inputs (s : IntermediateStructure) (groups : CubicLaw)
    (hn : n₀ ≤ P.card) (ht : orchardNumber P.card ≤ N P 3) : CosetModel P := by
  obtain ⟨F,hF,hc⟩ := large_cubic s hn ht
  obtain ⟨G,inst,⟨D⟩⟩ := groups F hF
  obtain ⟨C,hC⟩ := D.label P
  have ha : regularPart P F ⊆ P := (filter_subset _ _).trans (filter_subset _ _)
  have he : P \ regularPart P F ⊆ (P \ onCubic P F) ∪ (onCubic P F \ regularPart P F) := by
    intro p hp
    simp only [mem_sdiff,mem_union] at hp ⊢
    by_cases hx : p ∈ onCubic P F <;> tauto
  have he' := (card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add hc (at_most_one_singular hF P)))
  have eq := card_sdiff_add_card_eq_card ha
  have hp := D.pencil hF C hC
  have hl : 2^134 ≤ P.card := hn
  norm_num at hl he'
  obtain ⟨e,hcl⟩ := rigidity ha C (D.torsion _) hp (by omega) ht
  obtain ⟨H,g,hfin,hg,hlabels⟩ := coset_of_closed _ (card_pos.mp (by rw [C.size]; omega)) hcl
  have hmodel : CosetModel (regularPart P F) :=
    ⟨F,hF,G,inst,D,C,H,g,hfin,hg,
      fun x hx => ⟨(mem_filter.mp (mem_filter.mp hx).1).2,hC _ hx⟩,hlabels⟩
  exact e ▸ hmodel

lemma floor_real (n : ℕ) (hn : 3 ≤ n) :
    orchardNumber n = ⌊(n : ℝ) * (n-3) / 6⌋₊ + 1 := by
  have h : (n : ℝ) * (n-3) / 6 = ((n*(n-3) : ℕ) : ℝ) / (↑(6 : ℕ) : ℝ) := by
    rw [Nat.cast_mul,Nat.cast_sub hn]
    norm_num
  rw [h,Nat.floor_div_natCast,Nat.floor_natCast]
  rfl

theorem orchard_real_of_inputs (s : IntermediateStructure) (groups : CubicLaw)
    (P : Finset Point) (hn : 2^134 ≤ P.card) :
    N P 3 ≤ ⌊(P.card : ℝ) * (P.card - 3) / 6⌋₊ + 1 := by
  rw [← floor_real _ ((show 3 ≤ 2^134 by decide).trans hn)]
  exact orchard_of_inputs s groups P hn

end Orchard
