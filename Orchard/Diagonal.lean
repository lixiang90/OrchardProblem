module

public import Orchard.Extensions

/-! A sharper diagonal matching estimate. Average the reflection identity
only over successful partners of x. For a missing diagonal the omitted
partners include x itself, whose entire loss can be subtracted twice. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical
variable {G : Type} [AddCommGroup G]

lemma diagonal_average (A : Finset G) {x : G} (hx : x ∈ gaps A) :
    let m := A.card
    let d := loss A (third x)
    let w := loss A (third (third x x))
    let E := (errors A).card
    1 ≤ d ∧ w ≤ m ∧ (m-d)*w ≤ (m-d)*d + 2*(E-d) := by
  obtain ⟨ha,hn⟩ := mem_filter.mp hx
  let S := A.filter fun a => third x a ∈ A
  have hs : S ⊆ A.erase x := by
    intro y hy
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨fun e => hn (e ▸ h),hy⟩
  have hi : Set.MapsTo (third x) S S := by
    intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).2,by rw [third_inv]; exact (mem_filter.mp hy).1⟩
  have hc : S.card = A.card - loss A (third x) :=
    Nat.eq_sub_of_add_eq (hits_add_loss A x)
  have hl := sum_le_sum_of_subset (f := fun a => loss A (third a)) hs
  have he := add_sum_erase A (fun a => loss A (third a)) ha
  rw [sum_loss] at he
  have hv : ∑ a ∈ S, loss A (third (third x a)) ≤ ∑ a ∈ S, loss A (third a) := by
    apply sum_le_sum_of_injOn (third x) (third_inj x).injOn
    · exact image_subset_iff.mpr fun _ h => hi h
    · intros; exact le_rfl
    · intros; exact Nat.zero_le _
  have hh := sum_le_sum (s := S) (fun u _ => loss_three A x x u)
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,hc] at hh
  exact ⟨card_pos.mpr ⟨x,mem_filter.mpr ⟨ha,hn⟩⟩,card_filter_le _ _,by omega⟩

private lemma envelope {m d w E : ℕ} (lo : 20 ≤ m) (hi : m ≤ 23) (he : E+8 ≤ 3*m)
    (hd : 1 ≤ d) (hw : w ≤ m) (h : (m-d)*w ≤ (m-d)*d + 2*(E-d)) :
    2*w ≤ 3*d+9 := by
  by_contra! hh
  have hu : d ≤ 12 := by omega
  have hd' : d ≤ m := by omega
  have ht : 4*(E-d)+32+4*d ≤ 12*m := by omega
  have hb := Nat.mul_le_mul_left (m-d) (show 3*d+10 ≤ 2*w by omega)
  have e := Nat.sub_add_cancel hd'
  have hj : m*d+32 ≤ d*d+6*d+2*m := by
    nlinarith only [h,ht,hb,e,congrArg (· * d) e]
  by_cases h₁ : d = 1
  · rw [h₁] at hj
    omega
  nlinarith only [hj,hi,lo,hu,show 2 ≤ d by omega]

private lemma envelope20 {d w E : ℕ} (he : E ≤ 49)
    (hd : 1 ≤ d) (hw : w ≤ 20) (h : (20-d)*w ≤ (20-d)*d + 2*(E-d)) :
    10*w ≤ 13*d+47 := by
  by_contra! hh
  have hu : d ≤ 11 := by omega
  by_cases h₁ : 10 ≤ d
  · rcases (show d = 10 ∨ d = 11 by omega) with rfl|rfl <;> norm_num at h <;> omega
  have ht : 20*(E-d)+20*d ≤ 980 := by omega
  have hb := Nat.mul_le_mul_left (20-d) (show 13*d+48 ≤ 10*w by omega)
  have e := Nat.sub_add_cancel (show d ≤ 20 by omega)
  nlinarith only [h,ht,hb,e,congrArg (· * d) e,hd,show d ≤ 9 by omega]

lemma diagonal_sum (A : Finset G) (ht : TorsionBounds A) {a b c : ℕ}
    (h : ∀ x ∈ gaps A, a*loss A (third (third x x)) ≤ b*loss A (third x)+c) :
    a*(gaps A).card*A.card ≤ (4*a+b)*(errors A).card+c*(gaps A).card := by
  have hh := sum_hits_le A (gaps A) (fun x => third x x) 4
    (fun _ h => (mem_filter.mp h).2) (fun t => by
      apply (card_le_card _).trans (ht.two t)
      intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,he⟩)
  have hl := sum_loss_le A (gaps A) id Function.injective_id.injOn
    (fun _ h => (mem_filter.mp h).1)
  simp only [id_eq] at hl
  have he := sum_le_sum (s := gaps A) (fun x hx =>
    show a*A.card ≤ a*hits A (third x x) + b*loss A (third x)+c by
      rw [← hits_add_loss A (third x x),mul_add,add_assoc]
      exact Nat.add_le_add_left (h x hx) _)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at he
  nlinarith only [he,Nat.mul_le_mul_left a hh,Nat.mul_le_mul_left b hl]

/-- The exact orchard inequality holds on a smooth cubic locus from 20 on. -/
lemma chord_twenty {P : Finset Point} (C : Chords P G) (ht : TorsionBounds C.labels)
    (hn : 20 ≤ P.card) : N P 3 ≤ orchardNumber P.card := by
  rw [floor_iff (by omega)]
  have hid := triple_identity C.labels
  rw [C.count,C.size] at hid
  have hf := ht.three
  have hg := gap_bound C.labels ht
  rw [C.size] at hg
  by_cases h : 24 ≤ P.card
  · have := Nat.mul_le_mul_right (gaps C.labels).card h
    omega
  have hgf : (gaps C.labels).card + (flex C.labels).card ≤ P.card := by
    rw [← C.size]
    have hd : Disjoint (gaps C.labels) (flex C.labels) := by
      apply disjoint_left.mpr
      intro x hx hy
      exact (mem_filter.mp hx).2 (by rw [(mem_filter.mp hy).2]; exact (mem_filter.mp hy).1)
    rw [← card_union_of_disjoint hd]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  by_contra! bad
  have he : (errors C.labels).card + 8 ≤ 3*(gaps C.labels).card + 2*(flex C.labels).card := by
    rcases (show P.card = 20 ∨ P.card = 21 ∨ P.card = 22 ∨ P.card = 23 by omega) with
      h|h|h|h <;> rw [h] at hid bad <;> omega
  have hp := diagonal_sum C.labels ht (a := 2) (b := 3) (c := 9) (fun x hx => by
    obtain ⟨h₁,h₂,h₃⟩ := diagonal_average C.labels hx
    rw [C.size] at h₂ h₃
    exact envelope hn (by omega) (by omega) h₁ h₂ h₃)
  rw [C.size] at hp
  have hu := Nat.mul_le_mul_left (2*(gaps C.labels).card) hn
  have hm : P.card = 20 := by
    by_contra ne
    have := Nat.mul_le_mul_left (2*(gaps C.labels).card) (show 21 ≤ P.card by omega)
    omega
  have hE : (errors C.labels).card ≤ 49 := by omega
  have hq := diagonal_sum C.labels ht (a := 10) (b := 13) (c := 47) (fun x hx => by
    obtain ⟨h₁,h₂,h₃⟩ := diagonal_average C.labels hx
    rw [C.size,hm] at h₂ h₃
    exact envelope20 hE h₁ h₂ h₃)
  rw [C.size,hm] at hq
  omega

end Orchard
