module

public import Orchard.PolygonFacts

/-! Explicit sharpness of the ordinary-line bound at every even size ≥ 8.
Move the vertices and the points at infinity into a common affine chart. -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Orchard
open Param

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
private lemma inf_ne_zero (i : ZMod m) : infPt i ≠ 0 := by
  intro e
  have h := sin_sq_add_cos_sq (angle i)
  simp [infPt] at e
  simp [e.1,e.2] at h

private lemma separate_dir {i j : ZMod m} (h : samePoint (infPt i) (infPt j)) : i = j := by
  obtain ⟨t,_,he⟩ := h
  by_contra hn
  apply angle_ne hn
  rw [sin_sub]
  have hs := congrArg Prod.fst he
  have hc := congrArg (fun v : Hom => v.2.1) he
  simp [infPt] at hs hc
  rw [hc,hs]
  ring

private lemma separate_circ (hm : 4 ≤ m) {i j : ZMod m}
    (h : samePoint (circ i) (circ j)) : i = j := by
  obtain ⟨a,_,b,_,ne⟩ := one_lt_card.mp
    (show 1 < (univ : Finset (ZMod m)).card by rw [card_univ,ZMod.card]; omega)
  obtain ⟨s,hs,he⟩ := h
  by_contra hn
  have h : ∀ k : ZMod m, i+j=k := by
    intro k
    apply (chord_span i j k hn).mp
    refine ⟨s⁻¹,0,?_⟩
    rw [he,inv_smul_smul₀ hs,zero_smul,add_zero]
  exact ne ((h a).symm.trans (h b))

theorem polygon_exists (m : ℕ) (hm : 4 ≤ m) :
    ∃ X : Finset Point, X.card = 2*m ∧ PolygonModel X := by
  let _ : NeZero m := ⟨by omega⟩
  let rep : Bool × ZMod m → Hom := fun a => if a.1 then circ a.2 else infPt a.2
  have hu : ∀ i ∈ univ, rep i ≠ 0 := by
    rintro ⟨b,i⟩ _
    cases b
    · exact inf_ne_zero i
    · simp [rep,circ]
  obtain ⟨M,f,hf⟩ := finite_chart univ rep hu
  have hi : Function.Injective f := by
    intro x y he
    obtain ⟨s,hs,hx⟩ := hf x (mem_univ _)
    obtain ⟨t,ht,hy⟩ := hf y (mem_univ _)
    have h : samePoint (rep x) (rep y) := by
      rw [he,hy] at hx
      exact ⟨s⁻¹*t,mul_ne_zero (inv_ne_zero hs) ht,by
        rw [mul_smul,hx,inv_smul_smul₀ hs]⟩
    rcases x with ⟨b,i⟩
    rcases y with ⟨c,j⟩
    cases b <;> cases c
    · exact congrArg (fun w => (false,w)) (separate_dir h)
    · obtain ⟨z,hz,h⟩ := h
      have := congrArg (fun v : Hom => v.2.2) h
      simp [rep,circ,infPt,Ne.symm hz] at this
    · obtain ⟨z,hz,h⟩ := h
      have := congrArg (fun v : Hom => v.2.2) h
      simp [rep,circ,infPt] at this
    · exact congrArg (fun w => (true,w)) (separate_circ hm h)
  have hc : (univ.image f).card = 2*m := by
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_prod,Fintype.card_bool,ZMod.card]
  refine ⟨_,hc,m,M,hc,?_⟩
  intro x hx
  obtain ⟨⟨b,i⟩,hi,rfl⟩ := mem_image.mp hx
  have h := hf _ hi
  refine ⟨i.val,i.val_lt,?_⟩
  have he : angle i = π*i.val/m := by rw [angle,mul_comm (i.val : ℝ)]
  cases b
  · right
    change samePoint _ (infPt i) at h
    rwa [infPt,he] at h
  · left
    change samePoint _ (circ i) at h
    rwa [circ,he,show 2*(π*i.val/m)=2*π*i.val/m by ring] at h

theorem dirac_attain (m : ℕ) (hm : 4 ≤ m) :
    ∃ X : Finset Point, X.card = 2*m ∧ noncollinear X ∧ N X 2 = m := by
  obtain ⟨X,hc,hX⟩ := polygon_exists m hm
  have he := (polygon_facts X hX (by omega)).base
  refine ⟨X,hc,⟨by omega,?_⟩,by omega⟩
  intro l hl
  by_contra! hh
  have hs : onLine X l = X := eq_of_subset_of_card_le (filter_subset _ _) hh
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hl
  have hm' : LineModel X := by
    refine ⟨joinPair (a,b),⟨a,b,(mem_offDiag.mp hab).2.2,rfl⟩,?_⟩
    intro x hx
    exact (mem_onLine.mp (hs.symm ▸ hx : x ∈ onLine X (joinPair (a,b)))).2
  have := line_ordinary hm'
  omega

end Orchard
