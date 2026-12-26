module

public import Orchard.Wheel
public import Orchard.Torsion

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Orchard
namespace Wheel
variable {m : ℕ} [NeZero m] {X : Finset Point} (W : Wheel X m)
open Param

def normal (u : Hom) (i : ZMod m) :=
  u.1 * cos (2*angle i) + u.2.1 * sin (2*angle i) = u.2.2

lemma normal_of_mem {i : ZMod m} {p : Point} (hp : p ∈ W.tan i) :
    normal (W.M (liftPt p)) i := by
  have h : spans (circ i) (infPt (i+i)) (W.M (liftPt p)) :=
    (map_spans W.M (W.vert i) (W.dir (i+i))
      (show samePoint (W.M (liftPt p)) (W.M (liftPt p)) from ⟨1,one_ne_zero,by simp⟩)).mp hp
  obtain ⟨s,t,e⟩ := h
  have hsin := (phase_chord i i (i+i)).mpr rfl
  rw [← two_mul,sin_sub] at hsin
  rw [e]
  simp only [normal,circ,infPt,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination s * (sin_sq_add_cos_sq (2*angle i)) + t * hsin

lemma difference {i j : ZMod m} {u : Hom} (ne : i ≠ j) (hi : normal u i) (hj : normal u j) :
    u.1 * sin (angle i + angle j) - u.2.1 * cos (angle i + angle j) = 0 := by
  have ha := Real.cos_sub_cos (2*angle i) (2*angle j)
  have hb := Real.sin_sub_sin (2*angle i) (2*angle j)
  rw [show (2*angle i + 2*angle j)/2 = angle i + angle j by ring,
      show (2*angle i - 2*angle j)/2 = angle i - angle j by ring] at ha hb
  unfold normal at *
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (angle_ne ne))
  linear_combination u.1 * ha + u.2.1 * hb - hi + hj

lemma no_three {i j k : ZMod m} {u : Hom} (hu : u ≠ 0)
    (h₁ : i ≠ j) (h₂ : i ≠ k) (h₃ : j ≠ k)
    (a : normal u i) (b : normal u j) (c : normal u k) : False := by
  have e := difference h₁ a b
  have f := difference h₂ a c
  have h := angle_ne h₃
  rw [show angle j - angle k = (angle i + angle j) - (angle i + angle k) by ring,sin_sub] at h
  have hu₁ : u.1 = 0 := by
    apply mul_left_cancel₀ h
    linear_combination cos (angle i+angle k)*e - cos (angle i+angle j)*f
  have hu₂ : u.2.1 = 0 := by
    apply mul_left_cancel₀ h
    linear_combination sin (angle i+angle k)*e - sin (angle i+angle j)*f
  have hu₃ : u.2.2 = 0 := by simpa [normal,hu₁,hu₂] using a.symm
  exact hu (Prod.ext hu₁ (Prod.ext hu₂ hu₃))

include W in
lemma star_bound (hm : 4 ≤ m) (p : Point) : (star (rich X 2) p).card ≤ 2 := by
  let S := (univ : Finset (ZMod m)).filter fun i => p ∈ W.tan i
  have hs : star (rich X 2) p ⊆ S.image W.tan := by
    intro l hl
    obtain ⟨hl,hp⟩ := mem_filter.mp hl
    rw [W.ordinary hm] at hl
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hp⟩,rfl⟩
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  by_contra! hc
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < S.card by omega)
  have hsub : ¬ S ⊆ ({i,j} : Finset (ZMod m)) := by
    intro h
    have := card_le_card h
    rw [card_eq_two.mpr ⟨i,j,hij,rfl⟩] at this
    omega
  obtain ⟨k,hk,hn⟩ := not_subset.mp hsub
  simp only [mem_insert,mem_singleton,not_or] at hn
  have hu : W.M (liftPt p) ≠ 0 := fun he =>
    lift_nonzero p (W.M.injective (he.trans (map_zero W.M).symm))
  exact no_three hu hij (Ne.symm hn.1) (Ne.symm hn.2) (W.normal_of_mem (mem_filter.mp hi).2)
    (W.normal_of_mem (mem_filter.mp hj).2) (W.normal_of_mem (mem_filter.mp hk).2)

lemma remove_count {p : Point} (f : ZMod m → Flat)
    (ht : ∀ i, f i ∈ star (rich X 2) p ∨ f i ∈ star (rich X 3) p)
    (h₂ : ∀ i j, f i ∈ rich X 2 → f i = f j → i = j)
    (h₃ : ∀ i, ∃ k, ∀ j, f i = f j → j = i ∨ j = k) :
    m ≤ (star (rich X 2) p).card + 2 * (star (rich X 3) p).card := by
  let A := star (rich X 2) p
  let B := star (rich X 3) p
  let fiber (l : Flat) := (univ.filter fun j => f j = l).card
  have h : m = ∑ l ∈ A ∪ B, fiber l := by
    rw [← ZMod.card m,← card_univ]
    exact card_eq_sum_card_fiberwise (f := f) (fun i _ => mem_union.mpr (ht i))
  have ha : ∀ l ∈ A, fiber l ≤ 1 := by
    intro l hl
    apply card_le_one.mpr
    intro i hi j hj
    have e := (mem_filter.mp hi).2
    exact h₂ i j (by rw [e]; exact (mem_filter.mp hl).1) (e.trans (mem_filter.mp hj).2.symm)
  have hb : ∀ l ∈ B, fiber l ≤ 2 := by
    intro l _
    by_cases he : ∃ i, f i = l
    · obtain ⟨i,rfl⟩ := he
      obtain ⟨k,hk⟩ := h₃ i
      have hs : (univ.filter fun j => f j = f i) ⊆ ({i,k} : Finset (ZMod m)) := by
        intro j hj
        simpa only [mem_insert,mem_singleton] using hk j (mem_filter.mp hj).2.symm
      exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))
    · push Not at he
      simp [fiber, he]
  have hA := sum_le_card_nsmul A fiber 1 ha
  have hB := sum_le_card_nsmul B fiber 2 hb
  have hi : (∑ l ∈ A ∪ B, fiber l) + (∑ l ∈ A ∩ B, fiber l) =
      A.sum fiber + B.sum fiber := sum_union_inter
  rw [smul_eq_mul] at hA hB
  change m ≤ A.card + 2 * B.card
  omega

include W in
lemma remove_bound (hm : 4 ≤ m) {p : Point} (hp : p ∈ X) :
    m ≤ 2 + 2 * (star (rich X 3) p).card := by
  have ht : ∀ i j, W.side i j ∈ rich X 2 ∨ W.side i j ∈ rich X 3 := by
    intro i j
    by_cases e : j = i+i
    · subst j; exact Or.inl (W.tangent_rich i)
    · exact Or.inr (W.side_rich e)
  refine le_trans ?_ (Nat.add_le_add_right (W.star_bound hm p) _)
  rcases (W.cover _).mp hp with ⟨i,rfl⟩|⟨j,rfl⟩
  · have hf : Function.Injective (W.side i) := by
      intro j k e
      apply (W.dir_side i k j).mp
      rw [← e]
      exact right_mem_affineSpan_pair _ _ _
    apply remove_count (W.side i)
    · intro j
      have h : W.V i ∈ W.side i j := left_mem_affineSpan_pair _ _ _
      exact (ht i j).imp (fun hh => mem_filter.mpr ⟨hh,h⟩) (fun hh => mem_filter.mpr ⟨hh,h⟩)
    · exact fun _ _ _ e => hf e
    · exact fun i => ⟨i,fun j e => Or.inl (hf e).symm⟩
  · have he : ∀ i k, W.side i j = W.side k j → k = i ∨ i+k = j := by
      intro i k e
      apply (W.vert_side i j k).mp
      rw [e]
      exact left_mem_affineSpan_pair _ _ _
    apply remove_count (fun i => W.side i j)
    · intro i
      have h : W.D j ∈ W.side i j := right_mem_affineSpan_pair _ _ _
      exact (ht i j).imp (fun hh => mem_filter.mpr ⟨hh,h⟩) (fun hh => mem_filter.mpr ⟨hh,h⟩)
    · intro i k hi e
      rcases he i k e with hk|hk
      · exact hk.symm
      by_contra hn
      have ne : j ≠ i+i := fun h => hn (add_left_cancel (h.symm.trans hk.symm))
      exact (by decide : (2:ℕ) ≠ 3)
        ((mem_rich.mp hi).2.symm.trans (mem_rich.mp (W.side_rich ne)).2)
    · intro i
      refine ⟨j-i,fun k e => ?_⟩
      rcases he i k e with h|h
      · exact Or.inl h
      · exact Or.inr (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h))

end Wheel

theorem polygon_facts : PolygonFacts := by
  intro X hx hn
  obtain ⟨m,inst,hm,⟨W⟩⟩ := wheel_of_model hx hn
  have hb : 4 ≤ m := by omega
  refine ⟨?_,W.star_bound hb,?_,?_⟩
  · rw [N,W.ordinary hb,card_image_of_injective _ W.tangent_inj,card_univ,ZMod.card,hm]
  · intro p hp
    have := W.remove_bound hb hp
    omega
  · intro p hp
    have := W.rays_bound p hp
    omega

/-- A reduction of Theorem 1.2 that does not assume Theorem 2.2 or 2.4. -/
theorem theorem_1_2 {b : ℕ} (s : StructureAtOne b) :
    DiracMotzkinFrom (61*b + 109) := by
  intro R hnR hncR
  by_contra! hR
  obtain ⟨P,hcard,hord,hnc',hs⟩ := s R (by omega) (by omega)
  have hn : 61*b + 109 ≤ P.card := by omega
  have h : 2 * N P 2 < P.card := by omega
  have hnc := hnc' hncR
  rcases hs with hl|hx|hc
  · obtain ⟨l,hl,he⟩ := hl
    have hsize := card_sdiff_add_card_eq_card (filter_subset (fun x => x ∈ l) P)
    change (P \ onLine P l).card + (onLine P l).card = _ at hsize
    have hsmall := hnc.2 l hl
    obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < (P \ onLine P l).card)
    obtain ⟨hp,hpl⟩ := mem_sdiff.mp hp
    have hline := near_line hl hp (fun h => hpl (mem_onLine.mpr ⟨hp,h⟩))
    omega
  · obtain ⟨X,hD,he⟩ := hx
    exact h.not_ge (polygon_ordinary hD (by omega))
  · obtain ⟨X,⟨F,hF,G,inst,D,_,_,_,_,_,hx,_⟩,he⟩ := hc
    have hX : X ⊆ regularPart P F ∪ edits X P := by
      intro x h
      by_cases hxP : x ∈ P
      · exact mem_union_left _ (regular_of_rep D _ hxP (hx x h).2)
      exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨h,hxP⟩))
    have hsub : P \ regularPart P F ⊆ edits X P := by
      intro x h
      obtain ⟨hxP,hn⟩ := mem_sdiff.mp h
      by_cases hx : x ∈ X
      · exact (mem_union.mp (hX hx)).resolve_left hn
      exact mem_union_right _ (mem_sdiff.mpr ⟨hxP,hx⟩)
    have hb := (card_le_card hsub).trans he
    have ha : regularPart P F ⊆ P := (filter_subset _ _).trans (filter_subset _ _)
    have hsize := card_sdiff_add_card_eq_card ha
    obtain ⟨C,hC⟩ := D.label P
    have ho := cubic_ordinary ha C (D.torsion _) (D.pencil hF C hC) (by omega)
    omega

theorem dirac_motzkin (s : FullStructure) : ∃ n₀, DiracMotzkinFrom n₀ := by
  obtain ⟨b,hb⟩ := at_one s polygon_facts
  exact ⟨_,theorem_1_2 hb⟩

theorem model_bound {X : Finset Point} (h : Model X) (P : Finset Point) :
    N P 2 ≤ (10 + 2 * (edits X P).card) * P.card :=
  converse_1_5 polygon_facts h P

end Orchard
