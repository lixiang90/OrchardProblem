module

public import Orchard.Cosets
public import Orchard.GroupLaw
public import Orchard.Turn

/-! Obstructions to further exceptional sizes. A closed coset cannot be
extended by one point to give an exception of size at least twenty. More
generally the obstruction applies to e added points when n ≥ 2e + 18. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical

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

variable {P A : Finset Point}

lemma coset_pencil (hm : CosetModel A) {p : Point} (hp : p ∉ A) :
    (through A p).card ≤ 6 := by
  obtain ⟨F,hF,G,inst,D,C,H,g,_,hg,hx,hl⟩ := hm
  have hs : through A p ⊆ C.tangents p := by
    intro l h
    by_contra hn
    obtain ⟨x,hx,y,hy,_,_,n⟩ := C.missing (mem_sdiff.mpr ⟨h,hn⟩)
    apply n
    rw [hl]
    have e : third (C.lab x) (C.lab y) - g =
        -((C.lab x-g)+(C.lab y-g)+(g+g+g)) := by unfold third; abel
    rw [e]
    exact H.neg_mem (H.add_mem (H.add_mem ((hl _).mp (C.label_in hx))
      ((hl _).mp (C.label_in hy))) hg)
  apply (card_le_card hs).trans
  have eq : regularPart A F = A := Subset.antisymm
    ((filter_subset _ _).trans (filter_subset _ _))
    (fun x h => regular_of_rep D (C.lab x) h (hx x h).2)
  have hb := D.bound_polar (P := A) (p := p) hF
  rw [eq] at hb
  exact hb C (fun x h => (hx x h).2) hp

/-- In particular, the extra-point constructions for 11, 16 and 19
cannot continue to larger sizes just by changing the base coset. -/
theorem coset_extension (ha : A ⊆ P) (hm : CosetModel A)
    (hn : 2*(P \ A).card + 18 ≤ P.card) : N P 3 ≤ orchardNumber P.card := by
  have h₁ := mixed_lines ha
  have h₂ := spanned_double (P \ A)
  have h₃ := sum_le_sum (s := P \ A) fun _ hp => coset_pencil hm (mem_sdiff.mp hp).2
  rw [sum_const,smul_eq_mul] at h₃
  obtain ⟨_,_,G,inst,D,C,H,g,_,hg,_,hl⟩ := hm
  have hc : ∀ x ∈ C.labels, ∀ y ∈ C.labels, third x y ∈ C.labels := by
    intro x hx y hy
    rw [hl]
    have e : third x y - g = -((x-g)+(y-g)+(g+g+g)) := by unfold third; abel
    rw [e]
    exact H.neg_mem (H.add_mem (H.add_mem ((hl _).mp hx) ((hl _).mp hy)) hg)
  have ht := (C.closed_counts hc).2
  have hf := D.three_bound C.labels
  have he := card_sdiff_add_card_eq_card ha
  have hb : (P \ A).card + 18 ≤ A.card := by omega
  rw [floor_iff (by omega),← he]
  nlinarith only [h₁,h₂,h₃,ht,hf,Nat.mul_le_mul_right (P \ A).card hb]

/-- No exception consisting of smooth points on one irreducible cubic,
even when those points do not form a coset. -/
theorem smooth_bound {F : CubicForm} (hF : F.irred)
    (hP : regularPart P F = P) (hn : 24 ≤ P.card) : N P 3 ≤ orchardNumber P.card := by
  obtain ⟨G,inst,⟨D⟩⟩ := cubic_law F hF
  have hh := D.label P
  rw [hP] at hh
  obtain ⟨C,_⟩ := hh
  have t := D.torsion C.labels
  have h := triple_identity C.labels
  have hg := gap_bound C.labels t
  have hf := t.three
  rw [C.count,C.size] at h
  rw [C.size] at hg
  have := Nat.mul_le_mul_right (gaps C.labels).card hn
  rw [floor_iff (by omega)]
  omega

end Orchard
