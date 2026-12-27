module

public import Orchard.Savings

/-! Bound the conic from outside using the actual runs. Each uncovered
ray meets a conic in at most two points. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical
variable {P : Finset Point} {D : Conic} {q : Point}

namespace Sweep
variable (W : Sweep P)

lemma tangled_run {T : Point → Finset CubicForm} {d} (hT : W.Provides d T)
    (hq : q ∈ P \ onConic P D) :
    (tangled P D q).card ≤ 6*(T q).card + 2*((W.middle d).filter fun x => x.p = q).card := by
  choose S hc hs using tangled_piece hq
  let V (x : Flag) := onLine (onConic P D) x.l
  let M := (W.middle d).filter fun x => x.p = q
  have h₁ (x) (hx : x ∈ M) : (V x).card ≤ 2 := by
    have h := (W.mem_stops.mp (mem_filter.mp (mem_filter.mp hx).1).1).1.1
    obtain ⟨⟨a,b⟩,h,e⟩ := mem_image.mp h
    exact conic_line D P _ ⟨a,b,(mem_offDiag.mp h).2.2,e⟩
  have ht : tangled P D q ⊆ (T q).biUnion S ∪ M.biUnion V := by
    intro p hp
    have ha := (mem_filter.mp hp).1
    have hn : q ≠ p := fun e => (mem_sdiff.mp hq).2 (e.symm ▸ ha)
    rcases W.run_or_middle hT (mem_sdiff.mp hq).1 (mem_filter.mp ha).1 hn with hm|⟨F,hF,h⟩
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hm,rfl⟩,
        mem_onLine.mpr ⟨ha,right_mem_affineSpan_pair _ _ _⟩⟩)
    exact mem_union_left _ (mem_biUnion.mpr ⟨F,hF,hs F _ hp h⟩)
  have ha := sum_le_card_nsmul (T q) _ 6 fun F _ => hc F
  have hb := sum_le_card_nsmul M _ 2 h₁
  exact (card_le_card ht).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_biUnion_le.trans (ha.trans (by simp [mul_comm])))
      (card_biUnion_le.trans (hb.trans (by simp [M,mul_comm])))))

lemma tangled_all (D : Conic) (d : Bool) :
    ∑ q ∈ P \ onConic P D, (tangled P D q).card ≤ 2*(W.starts d).card + 2*W.cost d := by
  obtain ⟨T,hT,_,ht⟩ := W.provide d
  have hv := sum_le_sum fun q hq => W.tangled_run (D := D) hT (q := q) hq
  have hi := hv.trans (sum_le_sum_of_subset sdiff_subset)
  have ha : Set.MapsTo Flag.p (W.middle d : Set Flag) P :=
    fun _ hx => (mem_onLine.mp (W.mem_stops.mp (mem_filter.mp hx).1).1.2).1
  rw [sum_add_distrib,← mul_sum,← mul_sum,← card_eq_sum_card_fiberwise ha] at hi
  unfold cost
  omega
end Sweep

lemma conic_115 (h : Competitive P) (hn : 1750 ≤ P.card) (D : Conic) :
    (onConic P D).card ≤ 115 := by
  obtain ⟨W⟩ := Sweep.exists_sweep P
  have hs := W.start_limit h (by omega)
  have hc := (W.prices h (by omega)).1
  let A := onConic P D
  let B := P \ A
  have hb : 3*(∑ p ∈ A, (crowded B p).card) ≤ 295*P.card := by
    unfold B A
    rw [crowded_sum]
    have := W.tangled_all D true
    have := W.tangled_all D false
    omega
  have ho : ∑ p ∈ A, (ordinates P p).card ≤ 2 * P.card := by
    apply (sum_le_sum_of_subset (f := fun p => (ordinates P p).card)
      (show A ⊆ P from filter_subset _ _)).trans
    rw [ordinate_sum]
    exact Nat.mul_le_mul_left _ h.ordinary
  have hh := sum_le_sum (s := A) (fun p hp => conic_outside (D := D) hp)
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hh
  change A.card * P.card ≤ A.card * (2*A.card) + (∑ p ∈ A, (crowded B p).card) + _ at hh
  have hc' : A.card ≤ 660 := (conic_bounds h (h.cover19 (by omega)) D).2
  change A.card ≤ 115
  by_contra! hu
  obtain ⟨s,he⟩ := Nat.exists_eq_add_of_le (show 116 ≤ A.card from hu)
  have hsl := Nat.mul_le_mul_left s (show 2*A.card + 232 ≤ P.card by omega)
  rw [he] at hh hsl
  nlinarith only [hh,hsl,hn,hb,ho]

end Orchard
