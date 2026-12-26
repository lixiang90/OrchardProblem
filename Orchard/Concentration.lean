module

public import Orchard.Pruning

/-! A conic is either small or close to half the set. The second alternative
violates the global pair budget. A large irreducible cubic is then forced. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical
variable {P : Finset Point} {D : Conic} {k : ℕ} {p : Point} {T : Finset CubicForm}

lemma conic_outside (hp : p ∈ onConic P D) :
    P.card ≤ 2*(onConic P D).card + (crowded (P \ onConic P D) p).card +
      (ordinates P p).card := by
  let A := onConic P D
  let B := P \ A
  have hb : p ∉ B := fun h => (mem_sdiff.mp h).2 hp
  obtain ⟨f,hi,hf⟩ := ray_match (mem_filter.mp hp).1 (sdiff_subset : B ⊆ P) hb
  have ht : (singleRay P B p).card ≤ A.card := by
    apply card_le_card_of_injOn f _ hi
    intro q hq
    obtain ⟨h₄,h₅⟩ := mem_sdiff.mp (hf q hq).1
    exact by_contra (fun hx => h₅ (mem_sdiff.mpr ⟨h₄,hx⟩))
  have h₁ : B.card + A.card = P.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have h₂ := card_le_card_sdiff_add_card (s := B) (t := crowded B p ∪ ordinates P p)
  have h₃ := card_union_le (crowded B p) (ordinates P p)
  change P.card ≤ 2*A.card + (crowded B p).card + _
  unfold singleRay at ht
  omega

lemma conic_trim (hp : p ∈ onConic P D) (ht : CoversAt P p T) :
    P.card ≤ (onConic P D).card + 10*T.card + (removed P 10).card +
      (crowded (P \ onConic P D) p).card + (ordinates P p).card := by
  have choice (F : CubicForm) : ∃ V U : Finset Point, V.card + U.card ≤ 10 ∧
      ∀ q ∈ P \ onConic P D, q ∉ removed P 10 → F.eval (liftPt q) = 0 → q ∉ V →
        onCubic (onConic P D) F ⊆ U := by
    rcases conic_piece D P F with hc|⟨l,hl,hh⟩
    · exact ⟨∅,_,by rw [card_empty]; omega,fun _ _ _ _ _ => Subset.rfl⟩
    exact ⟨onLine (trimmed P 10) l,∅,by rw [card_empty,add_zero]; exact trimmed_limit (by decide) hl,
      fun q hq hz h n => (n (mem_onLine.mpr
        ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hq).1,hz⟩,hh q hq h⟩)).elim⟩
  choose V U hu he using choice
  let A := onConic P D
  let B := P \ A
  let S := singleRay P B p
  let Y := T.biUnion V
  let Z := removed P 10
  have hp' := (mem_filter.mp hp).1
  have hb : p ∉ B := fun e => (mem_sdiff.mp e).2 hp
  obtain ⟨f,hi,hf⟩ := ray_match hp' (sdiff_subset : B ⊆ P) hb
  have hc : (S \ (Y ∪ Z)).card ≤ (T.biUnion U).card := by
    apply card_le_card_of_injOn f _ (hi.mono (show ↑(S \ (Y ∪ Z)) ⊆ (S : Set Point) from
      fun _ hx => (mem_sdiff.mp hx).1))
    intro q hq
    obtain ⟨hq,hc⟩ := mem_sdiff.mp hq
    have hq' := (mem_sdiff.mp hq).1
    obtain ⟨h₁,_,h₂⟩ := hf q hq
    obtain ⟨h₃,h₄⟩ := mem_sdiff.mp h₁
    have ha : f q ∈ A := by_contra fun n => h₄ (mem_sdiff.mpr ⟨h₃,n⟩)
    have h₅ := (mem_sdiff.mp hq').1
    obtain ⟨F,hF,hw⟩ := ht q h₅ (fun e => hb (e.symm ▸ hq'))
    have hn : q ∉ V F := fun h => hc (mem_union_left _ (mem_biUnion.mpr ⟨F,hF,h⟩))
    exact mem_biUnion.mpr ⟨F,hF,he F q hq' (fun h => hc (mem_union_right _ h))
      (hw q (mem_onLine.mpr ⟨h₅,right_mem_affineSpan_pair _ _ _⟩)) hn
      (mem_filter.mpr ⟨ha,hw _ (mem_onLine.mpr ⟨h₃,h₂⟩)⟩)⟩
  have hd : Y.card + (S \ (Y ∪ Z)).card ≤ T.card * 10 := by
    have hh := sum_le_sum (s := T) (fun F _ => hu F)
    rw [sum_add_distrib,sum_const,smul_eq_mul] at hh
    exact (Nat.add_le_add card_biUnion_le (hc.trans card_biUnion_le)).trans hh
  have h₁ : B.card + A.card = P.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have h₂ : B.card ≤ S.card + (crowded B p ∪ ordinates P p).card :=
    card_le_card_sdiff_add_card
  have := card_union_le (crowded B p) (ordinates P p)
  have := card_le_card_sdiff_add_card (s := S) (t := Y ∪ Z)
  have := card_union_le Y Z
  change P.card ≤ A.card + _ + Z.card + (crowded B p).card + _
  omega

lemma conic_bounds (h : Competitive P) (hs : CoverBudget P k) (D : Conic) :
    let m := (onConic P D).card
    m * P.card ≤ 2*m*m + (6*k+2)*P.card ∧ m ≤ 34*k+14 := by
  obtain ⟨U,hu,hc⟩ := hs
  let A := onConic P D
  let B := P \ A
  have ha : A ⊆ P := filter_subset _ _
  have h₁ : ∑ p ∈ A, (U p).card ≤ k*P.card := (sum_le_sum_of_subset ha).trans hc
  have h₂ : ∑ p ∈ A, (crowded B p).card ≤ 6 * (∑ p ∈ B, (U p).card) := by
    rw [crowded_sum]
    have hv := sum_le_sum (s := B) fun q hq =>
      tangled_bound (hu q (mem_sdiff.mp hq).1) (D := D) hq
    rw [← mul_sum] at hv
    exact hv
  have hj : (∑ p ∈ B, (U p).card) + (∑ p ∈ A, (U p).card) ≤ k*P.card :=
    (sum_sdiff ha).trans_le hc
  have h₃ : ∑ p ∈ A, (ordinates P p).card ≤ 2 * P.card := by
    apply (sum_le_sum_of_subset (f := fun p => (ordinates P p).card) ha).trans
    rw [ordinate_sum]
    exact Nat.mul_le_mul_left _ h.ordinary
  change A.card * P.card ≤ 2*A.card*A.card + _ ∧ A.card ≤ _
  constructor
  · have hh := sum_le_sum (s := A) (fun p hp => conic_outside (D := D) hp)
    rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hh
    change A.card * P.card ≤ A.card * (2*A.card) +
      (∑ p ∈ A, (crowded B p).card) + _ at hh
    nlinarith only [hh,h₂,h₃,hj,Nat.zero_le (∑ p ∈ A, (U p).card)]
  have hp (p : Point) (hp : p ∈ A) :
      3*P.card ≤ 10*(10*(U p).card + (crowded B p).card) + 15*(ordinates P p).card+10 := by
    have ht := conic_trim (D := D) hp (hu p (ha hp))
    change P.card ≤ A.card + _ + _ + (crowded B p).card + _ at ht
    have he := conic_half (D := D) hp
    change 2*A.card ≤ _ at he
    have := removed_limit h 10
    omega
  have hv := sum_le_sum hp
  simp only [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at hv
  apply le_of_mul_le_mul_right _ (show 0 < P.card from lt_of_lt_of_le (by decide) h.1)
  nlinarith only [hv,h₁,h₂,h₃,hj,card_le_card ha]

lemma small_conic (h : Competitive P) (hs : CoverBudget P k) (hk : 29 ≤ k)
    (hn : (9*k+18)*k ≤ P.card) (D : Conic) : (onConic P D).card < 6*k+12 := by
  obtain ⟨hm,hb⟩ := conic_bounds h hs D
  by_contra! he
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le he
  have hh : 2*(onConic P D).card + 2*(6*k+12) ≤ P.card := by
    nlinarith only [hb,hn,hk,Nat.mul_le_mul_left k hk]
  have ht := Nat.mul_le_mul_left d hh
  rw [hd] at ht hm
  nlinarith only [ht,hm,hn,hk,Nat.mul_le_mul_left k hk]

lemma concentrated (h : Competitive P) (hs : CoverBudget P k)
    (hk : 29 ≤ k) (hn : (9*k+18)*k ≤ P.card) : AlmostCubic P (9*k+11) := by
  obtain ⟨F,hF,hm⟩ := (dominant_component h hs hk hn).resolve_right
    (fun ⟨D,e⟩ => (small_conic h hs hk hn D).not_ge e)
  obtain ⟨T,ht,hc⟩ := hs
  refine ⟨F,hF,?_⟩
  have hv := sum_le_sum (s := P \ onCubic P F) (fun p hp =>
    (ht p (mem_sdiff.mp hp).1).irred_bound (mem_sdiff.mp hp).1 hF (mem_sdiff.mp hp).2)
  rw [sum_const,smul_eq_mul,← mul_sum] at hv
  have hb := hv.trans (Nat.mul_le_mul_left _ ((sum_le_sum_of_subset sdiff_subset).trans hc))
  have he := card_sdiff_add_card_eq_card (filter_subset (fun x => F.eval (liftPt x) = 0) P)
  change (P \ onCubic P F).card + (onCubic P F).card = P.card at he
  by_contra! hh
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hm
  have ht := Nat.mul_le_mul_left d hh
  rw [hd] at he hb
  nlinarith only [ht,he,hb,hn,hk,Nat.mul_le_mul_left k hk,congrArg (fun n => k*n) he]

end Orchard
