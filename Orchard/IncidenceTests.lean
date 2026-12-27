module

public import Orchard.Degrees
public import Orchard.Hexagon

/-! Geometric tests for an incidence table. The word enumeration is
separate from these theorems. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical

/-- Pappus for exact three-point lines. Apply the nine-point theorem to
the cubic consisting of the two original lines and the line through the
first two cross-intersections. -/
theorem pappus_rows {P : Finset Point} {a b c x y z p q r : Point}
    {L M A B C D E F : Flat} (hl : Row P L a b c) (hm : Row P M x y z)
    (hA : Row P A b z r) (hB : Row P B x q c) (hC : Row P C p a y)
    (hD : Row P D b x p) (hE : Row P E z q a) (hF : Row P F r c y)
    (hne : (A ≠ D ∧ A ≠ E ∧ A ≠ F) ∧ (B ≠ D ∧ B ≠ E ∧ B ≠ F) ∧
      (C ≠ D ∧ C ≠ E ∧ C ≠ F))
    (np : p ≠ q) (nl : r ∉ L) (nm : r ∉ M) : r ∈ joinPair (p,q) := by
  have form {l : Flat} (h : l ∈ rich P 3) :
      ∃ f : Lin, ∀ u, f (liftPt u) = 0 ↔ u ∈ l := by
    obtain ⟨⟨s,t⟩,hst,e⟩ := mem_image.mp (mem_rich.mp h).1
    exact ⟨Interp.line s t,fun u => e ▸ Interp.line_zero (mem_offDiag.mp hst).2.2⟩
  obtain ⟨f,hf⟩ := form hl.1
  obtain ⟨g,hg⟩ := form hm.1
  by_contra no
  let T := Interp.product f g (Interp.line p q)
  have hn : T (liftPt r) (liftPt r) (liftPt r) ≠ 0 := by
    intro he
    simp only [T,Interp.product_apply,mul_eq_zero,hf,hg,Interp.line_zero np] at he
    exact he.elim nl (fun k => k.elim nm no)
  let H : CubicForm := ⟨T,_,hn⟩
  have h (u : Point) : ZeroAt H u ↔ u ∈ L ∨ u ∈ M ∨ u ∈ joinPair (p,q) := by
    simp only [ZeroAt,CubicForm.eval,H,T,Interp.product_apply,mul_eq_zero,hf,hg,
      Interp.line_zero np]
  have left (u : Point) (hu : u ∈ ({a,b,c} : Finset Point)) : ZeroAt H u :=
    (h _).mpr (.inl (mem_onLine.mp (show u ∈ onLine P L from hl.2.symm ▸ hu)).2)
  have right (u : Point) (hu : u ∈ ({x,y,z} : Finset Point)) : ZeroAt H u :=
    (h _).mpr (.inr (.inl (mem_onLine.mp (show u ∈ onLine P M from hm.2.symm ▸ hu)).2))
  have hp : ZeroAt H p := (h _).mpr (.inr (.inr (left_mem_affineSpan_pair _ _ _)))
  have hq : ZeroAt H q := (h _).mpr (.inr (.inr (right_mem_affineSpan_pair _ _ _)))
  exact hn ((hexagon hA hB hC hD hE hF hne (left b (by simp)) (right y (by simp)) hq
    (right x (by simp)) hp (left c (by simp)) (left a (by simp))).mp (right z (by simp)))

/-- A nonnegative nonzero combination of columns after weighting the
equations contradicts any solution with all coordinates positive. -/
theorem positive_gap_obstruction {ι κ : Type} (I : Finset ι) (J : Finset κ)
    (A : ι → κ → ℤ) (w : ι → ℤ) (m : κ → ℝ)
    (hp : ∀ j ∈ J, 0 < m j)
    (hz : ∀ i ∈ I, ∑ j ∈ J, (A i j : ℝ) * m j = 0)
    (hn : ∀ j ∈ J, 0 ≤ ∑ i ∈ I, w i * A i j)
    (ht : ∃ j ∈ J, 0 < ∑ i ∈ I, w i * A i j) : False := by
  have h : 0 < ∑ j ∈ J, ((∑ i ∈ I, w i * A i j : ℤ) : ℝ) * m j := by
    apply sum_pos'
    · intro j hj
      exact mul_nonneg (by exact_mod_cast hn j hj) (hp j hj).le
    obtain ⟨j,hj,hj'⟩ := ht
    exact ⟨j,hj,mul_pos (by exact_mod_cast hj') (hp j hj)⟩
  simp only [Int.cast_sum,Int.cast_mul,sum_mul,mul_assoc] at h
  rw [sum_comm] at h
  have he := sum_eq_zero (s := I)
    (f := fun i => ∑ j ∈ J, (w i : ℝ) * ((A i j : ℝ) * m j))
    (fun i hi => by rw [← mul_sum,hz i hi,mul_zero])
  exact (ne_of_gt h) he

/-- If the 16 ordinary lines have no isolated edge then there are at
least two choices of a point of degree three whose neighbours are leaves. -/
theorem twenty_centres {P : Finset Point} (hn : P.card = 20)
    (ht : orchardNumber P.card < N P 3) (ho : N P 2 = 16)
    (hc : cleanEdges P = ∅) :
    2 ≤ (P.filter fun p => (linesAt P 2 p).card = 3 ∧
      ∀ l ∈ linesAt P 2 p, ∀ q ∈ onLine P l, q ≠ p → (linesAt P 2 q).card = 1).card := by
  obtain ⟨hu,hv⟩ := twenty_refined hn ht
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at hv
  have h₄ : N P 4 = 0 := by omega
  let d (p : Point) := (linesAt P 2 p).card
  let H := multipleOrdinary P
  let J := (rich P 2).filter fun l => 2 ≤ (onLine H l).card
  let T := H.filter fun p => d p = 3
  have degree (p) (hp : p ∈ P) : d p = 1 ∨ d p = 3 ∨ 5 ≤ d p := by
    have e := point_total hp hu
    have h : (linesAt P 4 p).card = 0 :=
      Nat.eq_zero_of_le_zero ((card_filter_le _ _).trans h₄.le)
    unfold d
    omega
  have hs : H ⊆ P := filter_subset _ _
  have hm (p) : p ∈ H ↔ p ∈ P ∧ 2 ≤ d p := mem_filter
  have bad (l) (hl : l ∈ rich P 2) : 1 ≤ (onLine H l).card := by
    by_contra! h
    have hz : l ∈ cleanEdges P := by
      apply mem_filter.mpr
      refine ⟨hl,?_⟩
      intro p hp k hk hpk n
      obtain ⟨hpp,hpl⟩ := mem_onLine.mp hp
      have hd : d p ≤ 1 := by
        by_contra! h'
        have : 0 < (onLine H l).card :=
          card_pos.mpr ⟨p,mem_onLine.mpr ⟨(hm _).mpr ⟨hpp,h'⟩,hpl⟩⟩
        omega
      have hu' := hu k hk
      have hlo := Sweep.size hk
      have h₂ : (onLine P k).card ≠ 2 := fun e => n (card_le_one.mp hd k
        (mem_filter.mpr ⟨mem_rich.mpr ⟨hk,e⟩,hpk⟩) l (mem_filter.mpr ⟨hl,hpl⟩))
      have he : (onLine P k).card ≠ 4 := fun e =>
        (card_pos.mpr (show (rich P 4).Nonempty from ⟨k,mem_rich.mpr ⟨hk,e⟩⟩)).ne' h₄
      omega
    rw [hc] at hz
    exact notMem_empty _ hz
  have line_sum (l) (hl : l ∈ rich P 2) :
      (onLine H l).card = 1 + (if l ∈ J then 1 else 0) := by
    have h := bad l hl
    have hh : onLine H l ⊆ onLine P l := filter_subset_filter _ hs
    have h' := (card_le_card hh).trans (mem_rich.mp hl).2.le
    simp only [J,mem_filter,hl,true_and]
    split <;> omega
  have sumH : ∑ p ∈ H, d p = 16 + J.card := by
    unfold d linesAt
    simp_rw [card_filter]
    rw [sum_comm]
    simp_rw [← card_filter]
    change ∑ l ∈ rich P 2, (onLine H l).card = _
    rw [sum_congr rfl line_sum,sum_add_distrib,sum_const,smul_eq_mul,mul_one,← card_filter,
      filter_mem_eq_inter,inter_eq_right.mpr (show J ⊆ rich P 2 from filter_subset _ _)]
    unfold N at ho
    omega
  have sumT : ∑ p ∈ P \ H, d p = (P \ H).card := by
    rw [sum_const_nat (m := 1),mul_one]
    intro p hp
    obtain ⟨hp,n⟩ := mem_sdiff.mp hp
    have := degree p hp
    have h' : ¬ 2 ≤ d p := fun h => n ((hm p).mpr ⟨hp,h⟩)
    omega
  have tot : ∑ p ∈ P, d p = 32 := by rw [show d = fun p => (linesAt P 2 p).card from rfl,
    sum_linesAt,ho]
  have eq := sum_sdiff hs (f := d)
  have hc' := card_sdiff_add_card_eq_card hs
  have lower : 5*H.card ≤ (∑ p ∈ H, d p) + 2*T.card := by
    have hb (p) (hp : p ∈ H) : 5 ≤ d p + 2*(if d p = 3 then 1 else 0) := by
      have := degree p (hs hp)
      have := (hm p).mp hp
      split <;> omega
    have h := sum_le_sum hb
    rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib,← mul_sum,← card_filter] at h
    exact h
  have upper : (J.biUnion (onLine P)).card ≤ 2*J.card := by
    refine card_biUnion_le.trans ?_
    rw [sum_const_nat (m := 2) (fun l hl => (mem_rich.mp (mem_filter.mp hl).1).2),mul_comm]
  refine le_trans (b := (T \ J.biUnion (onLine P)).card) ?_ (card_le_card ?_)
  · have ht' := card_le_card (show T ∩ J.biUnion (onLine P) ⊆ J.biUnion (onLine P) from
      inter_subset_right)
    have := card_sdiff_add_card_inter T (J.biUnion (onLine P))
    omega
  intro p hp
  obtain ⟨ht,n⟩ := mem_sdiff.mp hp
  obtain ⟨hh,hd⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨hs hh,hd,?_⟩
  intro l hl q hq ne
  obtain ⟨hl,hpl⟩ := mem_filter.mp hl
  obtain ⟨hpq,hql⟩ := mem_onLine.mp hq
  have hd' := degree q hpq
  by_contra no
  have hq' : q ∈ H := (hm _).mpr ⟨hpq,by change d q ≠ 1 at no; omega⟩
  have h2 : 1 < (onLine H l).card := one_lt_card.mpr
    ⟨q,mem_onLine.mpr ⟨hq',hql⟩,p,mem_onLine.mpr ⟨hh,hpl⟩,ne⟩
  exact n (mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨hl,h2⟩,mem_onLine.mpr ⟨hs hh,hpl⟩⟩)

end Orchard
