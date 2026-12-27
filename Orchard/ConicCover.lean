module

public import Orchard.StarCover

/-! Counting from both sides of a large conic. The first count controls the
number of outside points sharing a ray. The second covers the singletons
by lines. Neither count requires the long-grid component lemma. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical
variable {P : Finset Point} {p q : Point} {D : Conic} {T : Finset CubicForm}

lemma conic_piece (D : Conic) (P : Finset Point) (F : CubicForm) :
    (onCubic (onConic P D) F).card ≤ 6 ∨
    ∃ l : Flat, IsLine l ∧ ∀ q ∈ P \ onConic P D, F.eval (liftPt q) = 0 → q ∈ l := by
  by_cases h : (onCubic (onConic P D) F).card ≤ 6
  · exact Or.inl h
  obtain ⟨L,hL,he⟩ := Interp.conic_factor (D := D) (F := F)
    (S := onCubic (onConic P D) F) (fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2)
    (by omega) (fun _ hx => (mem_filter.mp hx).2)
  obtain ⟨l,hl,hh⟩ := linear_line hL
  right
  refine ⟨l,hl,?_⟩
  intro q hq hf
  rw [he] at hf
  exact hh q ((mul_eq_zero.mp hf).resolve_right
    (fun e => (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨(mem_sdiff.mp hq).1,e⟩)))

def tangled (P : Finset Point) (D : Conic) (q : Point) :=
  (onConic P D).filter fun p => q ∈ crowded (P \ onConic P D) p

lemma tangled_piece {D : Conic} (hq : q ∈ P \ onConic P D) (F : CubicForm) : ∃ S : Finset Point, S.card ≤ 6 ∧
      ∀ p ∈ tangled P D q, (∀ x ∈ onLine P (joinPair (q,p)), F.eval (liftPt x) = 0) → p ∈ S := by
  rcases conic_piece D P F with hF|⟨l,hl,hh⟩
  · refine ⟨_,hF,?_⟩
    intro p hp hf
    have hm := (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨hm,hf p (mem_onLine.mpr ⟨(mem_filter.mp hm).1,
      right_mem_affineSpan_pair _ _ _⟩)⟩
  refine ⟨onLine (onConic P D) l,(conic_line D P l hl).trans (by decide),?_⟩
  intro p hp hf
  obtain ⟨ha,hc⟩ := mem_filter.mp hp
  obtain ⟨_,r,hr,nr,hrl⟩ := mem_filter.mp hc
  have hq' := (mem_sdiff.mp hq).1
  have h₁ := hh q hq (hf q (mem_onLine.mpr ⟨hq',left_mem_affineSpan_pair _ _ _⟩))
  have h₂ := hh r hr (hf r (mem_onLine.mpr ⟨(mem_sdiff.mp hr).1,
    by unfold joinPair; rw [AffineSubspace.affineSpan_pair_comm]; exact hrl⟩))
  have hn : p ≠ q := fun e => (mem_sdiff.mp hq).2 (e ▸ ha)
  obtain ⟨u,v,ne,rfl⟩ := hl
  have hs : joinPair (u,v) ∈ spanned ({u,v} : Finset Point) := join_mem (by simp) (by simp) ne
  refine mem_onLine.mpr ⟨ha,?_⟩
  rw [← join_eq hs h₂ h₁ nr,
    join_eq (join_mem (mem_filter.mp ha).1 hq' hn) hrl (right_mem_affineSpan_pair _ _ _) nr]
  exact left_mem_affineSpan_pair _ _ _

lemma tangled_bound (h : CoversAt P q T) (hq : q ∈ P \ onConic P D) :
    (tangled P D q).card ≤ 6 * T.card := by
  have aux := tangled_piece hq
  choose S hc hs using aux
  have ht : tangled P D q ⊆ T.biUnion S := by
    intro p hp
    have ha := (mem_filter.mp hp).1
    have hn : q ≠ p := fun e => (mem_sdiff.mp hq).2 (e.symm ▸ ha)
    obtain ⟨F,hF,he⟩ := h p (mem_filter.mp ha).1 hn
    exact mem_biUnion.mpr ⟨F,hF,hs F _ hp he⟩
  exact (card_le_card ht).trans (card_biUnion_le.trans
    ((sum_le_card_nsmul T _ 6 (fun F _ => hc F)).trans (by simp [mul_comm])))

lemma crowded_sum (P : Finset Point) (D : Conic) :
    ∑ p ∈ onConic P D, (crowded (P \ onConic P D) p).card =
    ∑ q ∈ P \ onConic P D, (tangled P D q).card := by
  simp only [tangled,card_filter]
  simp only [crowded,card_filter,mem_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro p _
  simp [hq]

def conicCost (P : Finset Point) (D : Conic) (U : Point → Finset CubicForm) (p : Point) :=
  (U p).card + (crowded (P \ onConic P D) p).card + (ordinates P p).card

lemma conic_center (h : StarCover P) (ho : N P 2 ≤ P.card)
    (hm : 2^72 ≤ (onConic P D).card) :
    ∃ p ∈ onConic P D, ∃ T, CoversAt P p T ∧
      T.card + (crowded (P \ onConic P D) p).card + (ordinates P p).card ≤ 2^20 := by
  obtain ⟨U,hu,hc⟩ := h
  let A := onConic P D
  let B := P \ A
  have ha : A ⊆ P := filter_subset _ _
  have h₁ : ∑ p ∈ A, (U p).card ≤ 2^14*P.card := (sum_le_sum_of_subset ha).trans hc
  have h₂ : ∑ p ∈ A, (crowded B p).card ≤ 6 * (2^14 * P.card) := by
    rw [crowded_sum]
    have hv := sum_le_sum (s := B) fun q hq =>
      tangled_bound (hu q (mem_sdiff.mp hq).1) (D := D) hq
    rw [← mul_sum] at hv
    exact hv.trans (Nat.mul_le_mul_left _ ((sum_le_sum_of_subset sdiff_subset).trans hc))
  have h₃ : ∑ p ∈ A, (ordinates P p).card ≤ 2 * P.card := by
    apply (sum_le_sum_of_subset (f := fun p => (ordinates P p).card) ha).trans
    rw [ordinate_sum]
    omega
  have hh : ∑ p ∈ A, conicCost P D U p ≤ 2^17 * P.card := by
    unfold conicCost
    rw [sum_add_distrib,sum_add_distrib]
    change (∑ p ∈ A, (U p).card) + (∑ p ∈ A, (crowded B p).card) +
      (∑ p ∈ A, (ordinates P p).card) ≤ _
    norm_num at h₁ h₂ ⊢
    omega
  change 2^72 ≤ A.card at hm
  obtain ⟨p,hp,hmin⟩ := exists_min_image A (conicCost P D U) (card_pos.mp (by omega))
  refine ⟨p,hp,U p,hu _ (ha hp),?_⟩
  have hv := (sum_le_sum hmin).trans hh
  rw [sum_const,smul_eq_mul] at hv
  have hb : p ∉ B := fun h => (mem_sdiff.mp h).2 hp
  obtain ⟨f,hi,hf⟩ := ray_match (ha hp) (sdiff_subset : B ⊆ P) hb
  have ht : (singleRay P B p).card ≤ A.card := by
    apply card_le_card_of_injOn f _ hi
    intro q hq
    obtain ⟨h₄,h₅⟩ := mem_sdiff.mp (hf q hq).1
    exact by_contra (fun hx => h₅ (mem_sdiff.mpr ⟨h₄,hx⟩))
  have he : P.card ≤ 2*A.card + conicCost P D U p := by
    have h₄ := card_sdiff_add_card_eq_card ha
    have h₅ := card_le_card_sdiff_add_card (s := B) (t := crowded B p ∪ ordinates P p)
    have h₆ := card_union_le (crowded B p) (ordinates P p)
    change B.card + A.card = P.card at h₄
    unfold singleRay at ht
    change P.card ≤ 2*A.card + ((U p).card + (crowded B p).card + (ordinates P p).card)
    omega
  change conicCost P D U p ≤ 2^20
  by_contra! h'
  have he' := Nat.mul_le_mul_right (conicCost P D U p) hm
  have h'' := Nat.mul_le_mul_left A.card h'.le
  norm_num at hv he' h''
  omega


lemma conic_half (hp : p ∈ onConic P D) :
    2*(onConic P D).card ≤ P.card + (ordinates P p).card + 2 := by
  let C := (onConic P D).erase p
  have hc : C ⊆ P := (erase_subset _ _).trans (filter_subset _ _)
  have he : crowded C p = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨h,r,hr,ne,hl⟩ := mem_filter.mp hq
    obtain ⟨nq,hq⟩ := mem_erase.mp h
    obtain ⟨nr,hr⟩ := mem_erase.mp hr
    exact D.arc p q r (mem_filter.mp hp).2 (mem_filter.mp hq).2
      (mem_filter.mp hr).2 nq.symm nr ne hl
  obtain ⟨f,hi,hf⟩ := ray_match (mem_filter.mp hp).1 hc (notMem_erase _ _)
  have hh : (singleRay P C p).card ≤ (P \ C).card :=
    card_le_card_of_injOn f (fun q hq => (hf q hq).1) hi
  rw [singleRay,he,empty_union] at hh
  have h₁ := card_le_card_sdiff_add_card (s := C) (t := ordinates P p)
  have h₂ := card_sdiff_add_card_eq_card hc
  have h₃ : C.card = (onConic P D).card - 1 := card_erase_of_mem hp
  omega

lemma conic_choice (P : Finset Point) (D : Conic) (F : CubicForm) :
    ∃ l : Flat, ∃ U : Finset Point, IsLine l ∧ U.card ≤ 6 ∧
      ∀ q ∈ P \ onConic P D, F.eval (liftPt q) = 0 → q ∉ l →
        onCubic (onConic P D) F ⊆ U := by
  rcases conic_piece D P F with hc|⟨l,hl,hh⟩
  · obtain ⟨l,hl,_⟩ := line_at 0
    exact ⟨l,_,hl,hc,fun _ _ _ _ => Subset.rfl⟩
  exact ⟨l,∅,hl,by simp,fun q hq h n => (n (hh q hq h)).elim⟩

theorem StarCover.large_conic (h : StarCover P) (ho : N P 2 ≤ P.card)
    (hm : 2^72 ≤ (onConic P D).card) : LineCover P (2^64) (P.card / 2 + 2^76) := by
  obtain ⟨p,hp,T,ht,hs⟩ := conic_center h ho hm
  have hm' := conic_half hp
  choose L U hl hu he using conic_choice P D
  let A := onConic P D
  let B := P \ A
  let C := P \ (T.image L).biUnion (onLine P)
  let S := singleRay P B p
  have hp' := (mem_filter.mp hp).1
  have hb : p ∉ B := fun e => (mem_sdiff.mp e).2 hp
  obtain ⟨f,hi,hf⟩ := ray_match hp' (sdiff_subset : B ⊆ P) hb
  have hc : (C ∩ S).card ≤ (T.biUnion U).card := by
    apply card_le_card_of_injOn f _ (hi.mono (show ↑(C ∩ S) ⊆ (S : Set Point) from
      fun _ hx => (mem_inter.mp hx).2))
    intro q hq
    obtain ⟨hc,hq⟩ := mem_inter.mp hq
    have hq' := (mem_sdiff.mp hq).1
    obtain ⟨h₁,_,h₂⟩ := hf q hq
    obtain ⟨h₃,h₄⟩ := mem_sdiff.mp h₁
    have ha : f q ∈ A := by_contra fun n => h₄ (mem_sdiff.mpr ⟨h₃,n⟩)
    have h₅ := (mem_sdiff.mp hc).1
    obtain ⟨F,hF,hw⟩ := ht q h₅ (fun e => hb (e.symm ▸ hq'))
    have hn : q ∉ L F := fun h => (mem_sdiff.mp hc).2 (mem_biUnion.mpr
      ⟨L F,mem_image_of_mem _ hF,mem_onLine.mpr ⟨h₅,h⟩⟩)
    exact mem_biUnion.mpr ⟨F,hF,he F q hq'
      (hw q (mem_onLine.mpr ⟨h₅,right_mem_affineSpan_pair _ _ _⟩)) hn
      (mem_filter.mpr ⟨ha,hw _ (mem_onLine.mpr ⟨h₃,h₂⟩)⟩)⟩
  have hd : (C ∩ S).card ≤ T.card * 6 := hc.trans (card_biUnion_le.trans
    ((sum_le_card_nsmul T _ 6 (fun F _ => hu F)).trans (by simp)))
  have hi' : C ⊆ A ∪ (crowded B p ∪ ordinates P p) ∪ (C ∩ S) := by
    intro q hq
    by_cases ha : q ∈ A
    · exact mem_union_left _ (mem_union_left _ ha)
    by_cases hc : q ∈ crowded B p ∪ ordinates P p
    · exact mem_union_left _ (mem_union_right _ hc)
    exact mem_union_right _ (mem_inter.mpr ⟨hq,mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hq).1,ha⟩,hc⟩⟩)
  have hx := (card_le_card hi').trans (card_union_le _ _)
  have hy := card_union_le A (crowded B p ∪ ordinates P p)
  have hz := card_union_le (crowded B p) (ordinates P p)
  change T.card + (crowded B p).card + _ ≤ _ at hs
  change 2*A.card ≤ _ at hm'
  refine ⟨T.image L,card_image_le.trans (by norm_num at hs ⊢; omega),?_,?_⟩
  · intro l h
    obtain ⟨F,_,rfl⟩ := mem_image.mp h
    exact hl F
  change C.card ≤ _
  norm_num at hs ⊢
  omega

end Orchard
