module

public import Orchard.AllCubics

/-! Rule out exceptions near a closed coset, accounting for deletions as
well as insertions. In particular a single replacement never works at n ≥ 20. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical
variable {P X A : Finset Point} {G : Type} [AddCommGroup G]

lemma deletion_loss {B H : Finset G} (hb : B ⊆ H)
    (hc : ∀ x ∈ H, ∀ y ∈ H, third x y ∈ H) :
    (H \ B).card*B.card ≤ (errors B).card + (H \ B).card*(H \ B).card := by
  have hh (x) (hx : x ∈ H \ B) : B.card ≤ hits B x + (H \ B).card := by
    have hi : loss B (third x) ≤ (H \ B).card := by
      apply card_le_card_of_injOn (third x) _ (third_inj x).injOn
      intro y hy
      exact mem_sdiff.mpr ⟨hc _ (mem_sdiff.mp hx).1 _ (hb (mem_filter.mp hy).1),
        (mem_filter.mp hy).2⟩
    exact (hits_add_loss B x).symm.trans_le (Nat.add_le_add_left hi _)
  have hs := sum_le_sum hh
  rw [sum_const,sum_add_distrib,sum_const,smul_eq_mul,smul_eq_mul] at hs
  have hi := sum_hits_le B (H \ B) id 1 (fun _ h => (mem_sdiff.mp h).2)
    (fun _ => card_le_one.mpr fun _ h _ h' =>
      (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)
  simp only [id_eq,one_mul] at hi
  exact hs.trans (Nat.add_le_add_right hi _)

lemma deletion_gaps {B H : Finset G} (hb : B ⊆ H) (ht : TorsionBounds B)
    (hc : ∀ x ∈ H, ∀ y ∈ H, third x y ∈ H) :
    (gaps B).card ≤ 4*(H \ B).card := by
  have ha : Set.MapsTo (fun x => third x x) (gaps B) (↑(H \ B : Finset G) : Set G) := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hc _ (hb hx) _ (hb hx),hn⟩
  rw [card_eq_sum_card_fiberwise ha,mul_comm]
  apply (sum_le_card_nsmul _ _ 4 ?_).trans (by simp)
  intro t _
  exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (ht.two t)

lemma coset_deletions (hx : CosetModel X) (ha : A ⊆ X) :
    let d := (X \ A).card
    6*N A 3 + 3*A.card + d*A.card ≤ A.card*A.card + 6 + d*d + 12*d := by
  obtain ⟨_,_,G,inst,D,C,H,g,_,hg,_,hl⟩ := hx
  let B : Chords A G := ⟨C.lab,C.inj.mono ha,fun x hx y hy z hz =>
    C.chord _ (ha hx) _ (ha hy) _ (ha hz)⟩
  have hb : B.labels ⊆ C.labels := image_mono C.lab ha
  have hc : ∀ x ∈ C.labels, ∀ y ∈ C.labels, third x y ∈ C.labels := by
    intro x hx y hy
    rw [hl]
    have e : third x y - g = -((x-g)+(y-g)+(g+g+g)) := by unfold third; abel
    rw [e]
    exact H.neg_mem (H.add_mem (H.add_mem ((hl _).mp hx) ((hl _).mp hy)) hg)
  have hd : (C.labels \ B.labels).card = (X \ A).card := by
    rw [card_sdiff_of_subset hb,card_sdiff_of_subset ha,C.size,B.size]
  have ht := D.torsion B.labels
  have he := deletion_loss hb hc
  have hg := deletion_gaps hb ht hc
  have hh := triple_identity B.labels
  rw [B.count,B.size] at hh
  rw [hd,B.size] at he
  rw [hd] at hg
  have := ht.three
  dsimp only
  omega

lemma punctured_pencil (hx : CosetModel X) (ha : A ⊆ X) {p : Point} (hp : p ∉ X) :
    (through A p).card ≤ 6 + (X \ A).card := by
  have hi : through A p ⊆ through X p ∪ (X \ A).image (fun q => joinPair (p,q)) := by
    intro l hl
    obtain ⟨hr,hp'⟩ := mem_filter.mp hl
    obtain ⟨hl,he⟩ := mem_rich.mp hr
    by_cases h : ∃ q ∈ X \ A, q ∈ l
    · obtain ⟨q,hq,hh⟩ := h
      exact mem_union_right _ (mem_image.mpr ⟨q,hq,
        join_eq hl hp' hh (fun e => hp (e.symm ▸ (mem_sdiff.mp hq).1))⟩)
    have eq : onLine X l = onLine A l := by
      ext q
      rw [mem_onLine,mem_onLine]
      exact ⟨fun ⟨hq,hh⟩ => ⟨by_contra fun hn => h ⟨q,mem_sdiff.mpr ⟨hq,hn⟩,hh⟩,hh⟩,
        fun ⟨hq,hh⟩ => ⟨ha hq,hh⟩⟩
    have hc := (congrArg card eq).trans he
    exact mem_union_left _ (mem_filter.mpr ⟨mem_rich.mpr ⟨mem_spanned_of_two hl
      (by omega : 1 < (onLine X l).card),hc⟩,hp'⟩)
  exact (card_le_card hi).trans ((card_union_le _ _).trans
    (Nat.add_le_add (coset_pencil hx hp) card_image_le))

/-- Deleting d points from a coset and adding e arbitrary new ones. -/
theorem edited_coset (hx : CosetModel X) (hn : 3 ≤ P.card)
    (h : let d := (X \ P).card
         let e := (P \ X).card
         d*d+12*d+7*d*e+4*e*e+36*e ≤ (d+2*e)*P.card) :
    N P 3 ≤ orchardNumber P.card := by
  let A := P ∩ X
  have ha : A ⊆ P := inter_subset_left
  have hb : A ⊆ X := inter_subset_right
  have hd : X \ A = X \ P := by ext; simp [A]
  have he : P \ A = P \ X := by ext; simp [A]
  have ht := coset_deletions hx hb
  have hs := sum_le_sum (s := P \ X) fun p hp =>
    punctured_pencil hx hb (mem_sdiff.mp hp).2
  have hi := mixed_lines ha
  have hh := card_sdiff_add_card_eq_card ha
  have hm := spanned_double (P \ X)
  rw [sum_const,smul_eq_mul,hd] at hs
  dsimp only at ht h
  rw [hd] at ht
  rw [he] at hi hh
  rw [floor_iff hn,← hh]
  rw [← hh] at h
  nlinarith only [ht,hs,hi,hm,h]

theorem one_replacement (hx : CosetModel X) (hn : 20 ≤ P.card)
    (hd : (X \ P).card ≤ 1) (he : (P \ X).card ≤ 1) :
    N P 3 ≤ orchardNumber P.card := by
  apply edited_coset hx (by omega)
  rcases (show (X \ P).card = 0 ∨ (X \ P).card = 1 by omega) with h|h <;>
    rcases (show (P \ X).card = 0 ∨ (P \ X).card = 1 by omega) with k|k <;>
    simp [h,k] <;> omega

end Orchard
