module

public import Orchard.PolygonFacts
public import Orchard.Turn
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

/-- Distinct lines of one pencil have disjoint pairs of points of A. -/
lemma through_double {p : Point} (hp : p ∉ A) :
    2 * (through A p).card ≤ A.card := by
  have hs : (through A p).biUnion (onLine A) ⊆ A := by
    intro x hx
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
    exact (mem_onLine.mp h).1
  have he := card_le_card hs
  rw [card_biUnion] at he
  · rw [sum_const_nat (m := 2) (fun l (hl : l ∈ through A p) => (mem_rich.mp (mem_filter.mp hl).1).2),
      mul_comm] at he
    exact he
  intro l hl k hk ne
  apply disjoint_left.mpr
  intro x hx hy
  have n : p ≠ x := fun e => hp (e.symm ▸ (mem_onLine.mp hx).1)
  have h₁ := mem_filter.mp hl
  have h₂ := mem_filter.mp hk
  exact ne ((join_eq (mem_rich.mp h₁.1).1 h₁.2 (mem_onLine.mp hx).2 n).symm.trans
    (join_eq (mem_rich.mp h₂.1).1 h₂.2 (mem_onLine.mp hy).2 n))

lemma spanned_double (S : Finset Point) :
    2*(spanned S).card + S.card ≤ S.card*S.card := by
  have ht : ∀ l ∈ spanned S, 2 ≤ weight S l := by
    intro l hl
    have hs := Sweep.size hl
    rw [weight,offDiag_card]
    have := Nat.mul_le_mul_right (onLine S l).card hs
    omega
  have h := sum_le_sum ht
  rw [sum_const,smul_eq_mul,pair_count] at h
  have h' : S.card ≤ S.card*S.card := by nlinarith
  omega

/-- A quantitative penalty for exterior points. The missing diagonals
and missing secants now share the same error term. -/
theorem exterior_penalty (ha : A ⊆ P) (C : Chords A G)
    (tors : TorsionBounds C.labels) (pencils : ∀ p ∈ P \ A, C.Pencil p)
    (hm : 9 * (P \ A).card + 24 ≤ A.card) :
    let e := (P \ A).card
    12*N P 3 + 6*P.card + e*A.card ≤ 2*(P.card*P.card) + 12 + 4*e*e + 36*e := by
  have hs := sum_le_sum (s := P \ A) fun p hp =>
    C.pencil_sharp (mem_sdiff.mp hp).2 (pencils p hp)
  rw [← mul_sum,sum_const,smul_eq_mul] at hs
  have hd := sum_le_sum (s := P \ A) fun _ hp => through_double (mem_sdiff.mp hp).2
  rw [← mul_sum,sum_const,smul_eq_mul] at hd
  have hg := gap_bound C.labels tors
  rw [C.size] at hg
  have h : 3 * (∑ p ∈ P \ A, (through A p).card) + 3*(gaps C.labels).card ≤
      (errors C.labels).card + 18*(P \ A).card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < A.card by omega)
    nlinarith only [hs,hg,Nat.mul_le_mul_right (errors C.labels).card hm]
  have ht := triple_identity C.labels
  rw [C.count,C.size] at ht
  intro e
  unfold e
  rw [← card_sdiff_add_card_eq_card ha]
  nlinarith only [ht,tors.three,h,hd,mixed_lines ha,spanned_double (P \ A)]

/-- Equality leaves neither exterior points nor missing group sums. -/
theorem rigidity (ha : A ⊆ P) (C : Chords A G)
    (tors : TorsionBounds C.labels) (pencils : ∀ p ∈ P \ A, C.Pencil p)
    (hm : 9 * (P \ A).card + 51 ≤ A.card)
    (hr : orchardNumber P.card ≤ N P 3) :
    A = P ∧ (∀ x ∈ C.labels, ∀ y ∈ C.labels, third x y ∈ C.labels) := by
  have eq := card_sdiff_add_card_eq_card ha
  have ht := C.bound tors (by omega)
  have hl := floor_lower (show 3 ≤ P.card by omega) hr
  have hzero : (P \ A).card = 0 := by
    by_contra! hh
    have hb := exterior_penalty ha C tors pencils (by omega)
    have he : 4*(P \ A).card + 47 ≤ A.card := by omega
    nlinarith only [hl,hb,Nat.mul_le_mul_right (P \ A).card he,show 1 ≤ (P \ A).card by omega]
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

lemma large_cubic (s : IntermediateStructure) (hn : coarseThreshold ≤ P.card)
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

/-- The rigidity calculation needs only a small number of exterior points. -/
lemma extremal_near (groups : CubicLaw) {b : ℕ} (ha' : AlmostCubic P b)
    (hn : 10*(b+1)+51 ≤ P.card) (ht : orchardNumber P.card ≤ N P 3) : CosetModel P := by
  obtain ⟨F,hF,hc⟩ := ha'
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
  obtain ⟨e,hcl⟩ := rigidity ha C (D.torsion _) hp (by omega) ht
  obtain ⟨H,g,hfin,hg,hlabels⟩ := coset_of_closed _ (card_pos.mp (by rw [C.size]; omega)) hcl
  have hmodel : CosetModel (regularPart P F) :=
    ⟨F,hF,G,inst,D,C,H,g,hfin,hg,
      fun x hx => ⟨(mem_filter.mp (mem_filter.mp hx).1).2,hC _ hx⟩,hlabels⟩
  exact e ▸ hmodel

/-- The extremal configuration described at the end of §9. -/
theorem extremal_coset_of_inputs (s : IntermediateStructure) (groups : CubicLaw)
    (hn : coarseThreshold ≤ P.card) (ht : orchardNumber P.card ≤ N P 3) : CosetModel P := by
  exact extremal_near groups (large_cubic s hn ht)
    ((show 10*(2^75+1)+51 ≤ coarseThreshold by decide).trans hn) ht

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
