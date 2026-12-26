module

public import Orchard.Packed

/-! Keep the cubics that propagate and pay individually for the points on
the remaining rays. The resulting two bounds use the same family. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical
variable {P : Finset Point}

def unpaired (P : Finset Point) (p : Point) :=
  P.filter fun q => p ≠ q ∧ joinPair (p,q) ∈ exceptions P

lemma unpaired_sum (P : Finset Point) :
    ∑ p ∈ P, (unpaired P p).card = ∑ l ∈ exceptions P, weight P l := by
  let S := P.offDiag.filter fun q => joinPair q ∈ exceptions P
  have hh (p) (hp : p ∈ P) : (unpaired P p).card = (S.filter fun a => a.1 = p).card := by
    apply card_bij fun q _ => (p,q)
    · intro q hq
      obtain ⟨hq,ne,h⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hp,hq,ne⟩,h⟩,rfl⟩
    · exact fun _ _ _ _ h => congrArg Prod.snd h
    · rintro ⟨a,b⟩ h
      obtain ⟨hn,he⟩ := mem_filter.mp h
      change a = p at he
      subst a
      obtain ⟨hoff,hl⟩ := mem_filter.mp hn
      obtain ⟨_,hb,ne⟩ := mem_offDiag.mp hoff
      exact ⟨b,mem_filter.mpr ⟨hb,ne,hl⟩,rfl⟩
  rw [sum_congr rfl hh,← card_eq_sum_card_fiberwise
    (show Set.MapsTo Prod.fst (S : Set (Point × Point)) P from
      fun a ha => (mem_offDiag.mp (mem_filter.mp ha).1).1)]
  unfold S
  exact (weight_sum P (show exceptions P ⊆ spanned P from sdiff_subset)).symm

def omitted (P : Finset Point) (T : Point → Finset CubicForm) (p : Point) :=
  P.erase p \ (T p).biUnion (onCubic P)

namespace Sweep
variable (W : Sweep P) {x : Flag}

def gaps3 (d : Bool) := (W.middle d).filter fun x => x.l ∈ rich P 3

lemma exceptional_middle {d} (hx : x ∈ fans P (exceptions P)) (hd : x.dir = d) :
    x ∈ W.middle d \ W.gaps3 d := by
  obtain ⟨hl,hp⟩ := mem_fans.mp hx
  obtain ⟨hs,ht⟩ := mem_sdiff.mp hl
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨W.mem_stops.mpr
    ⟨⟨hs,hp⟩,fun h => ht h.1.tri.2,hd⟩,?_,?_⟩,fun h => ht (mem_filter.mp h).2⟩
  · intro h
    have hh : (W.system.prev (W.system.next x)).l ∈ rich P 3 := h.1.opp.edge.2
    rw [Rotation.prev_next] at hh
    exact ht hh
  intro h
  have hh : (W.system.next (W.system.prev x)).l ∈ rich P 3 := h.1.edge.2
  rw [Rotation.next_prev] at hh
  exact ht hh

lemma exceptional_size (d : Bool) :
    2*(W.gaps3 d).card + (fans P (exceptions P)).card ≤ 2*(W.middle d).card := by
  let S := W.middle d \ W.gaps3 d
  have hh : fans P (exceptions P) ⊆ S ∪ S.image Flag.o := by
    intro x hx
    by_cases h : x.dir = d
    · exact mem_union_left _ (W.exceptional_middle hx h)
    have hv : x.o.dir = d := by
      change (!x.dir) = d
      cases d <;> cases he : x.dir <;> simp_all
    exact mem_union_right _ (mem_image.mpr ⟨x.o,W.exceptional_middle
      ((show x.o ∈ fans P (exceptions P) by simpa only [mem_fans,Flag.ol,Flag.op] using hx)) hv,Flag.oo _⟩)
  have he : S.card + (W.gaps3 d).card = (W.middle d).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have := (card_le_card hh).trans (card_union_le _ _)
  have := card_image_le (s := S) (f := Flag.o)
  omega

lemma omitted_sum {d} {T : Point → Finset CubicForm} (hT : W.Provides d T) :
    (∑ p ∈ P, (omitted P T p).card) ≤
      (∑ l ∈ exceptions P, weight P l) + 2*(W.gaps3 d).card := by
  let V (x : Flag) := (onLine P x.l).erase x.p
  have hw (x) (hx : x ∈ W.gaps3 d) : (V x).card ≤ 2 := by
    have ha := (W.mem_stops.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
    rw [show V x = (onLine P x.l).erase x.p from rfl,
      card_erase_of_mem ha.2,(mem_rich.mp (mem_filter.mp hx).2).2]
  have localBound (p : Point) (hp : p ∈ P) :
      (omitted P T p).card ≤ (unpaired P p).card +
        2*((W.gaps3 d).filter fun x => x.p = p).card := by
    let X := (W.gaps3 d).filter fun x => x.p = p
    have hs : omitted P T p ⊆ unpaired P p ∪ X.biUnion V := by
      intro q hq
      obtain ⟨hq,hno⟩ := mem_sdiff.mp hq
      obtain ⟨ne,hq⟩ := mem_erase.mp hq
      by_cases e : joinPair (p,q) ∈ rich P 3
      · rcases W.run_or_middle hT hp hq ne.symm with hm|⟨F,hF,h⟩
        · exact mem_union_right _ (mem_biUnion.mpr ⟨⟨joinPair (p,q),p,d⟩,
            mem_filter.mpr ⟨mem_filter.mpr ⟨hm,e⟩,rfl⟩,
            mem_erase.mpr ⟨ne,mem_onLine.mpr ⟨hq,right_mem_affineSpan_pair _ _ _⟩⟩⟩)
        exact (hno (mem_biUnion.mpr ⟨F,hF,mem_filter.mpr
          ⟨hq,h q (mem_onLine.mpr ⟨hq,right_mem_affineSpan_pair _ _ _⟩)⟩⟩)).elim
      exact mem_union_left _ (mem_filter.mpr ⟨hq,ne.symm,
        mem_sdiff.mpr ⟨join_mem hp hq ne.symm,e⟩⟩)
    have hc : (X.biUnion V).card ≤ 2*X.card := card_biUnion_le.trans
      ((sum_le_card_nsmul X _ 2 (fun x hx => hw x (mem_filter.mp hx).1)).trans
        (by simp [mul_comm]))
    exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hc _))
  have ha : Set.MapsTo Flag.p (W.gaps3 d : Set Flag) P :=
    fun _ h => (mem_onLine.mp (W.mem_stops.mp (mem_filter.mp (mem_filter.mp h).1).1).1.2).1
  have := sum_le_sum localBound
  rwa [sum_add_distrib,unpaired_sum,← mul_sum,← card_eq_sum_card_fiberwise ha] at this

end Sweep

theorem Competitive.sparse (h : Competitive P) (hn : 4 ≤ P.card) :
    ∃ T : Point → Finset CubicForm, (∀ p, ∀ F ∈ T p, ZeroAt F p) ∧
      (∑ p ∈ P, (T p).card) + 2*(4*P.card - (fans P (exceptions P)).card) ≤ 27*P.card ∧
      (∑ p ∈ P, (9*(T p).card + (omitted P T p).card)) +
        20*(4*P.card - (fans P (exceptions P)).card) ≤ 245*P.card := by
  obtain ⟨W⟩ := Sweep.exists_sweep P
  obtain ⟨d,hd⟩ := W.cheap_direction h hn
  obtain ⟨T,hT,hp,ht⟩ := W.provide d
  have := W.omitted_sum hT
  have := W.exceptional_size d
  have := h.budget
  have := h.exceptional_flags
  unfold Sweep.cost at hd
  refine ⟨T,hp,by omega,?_⟩
  rw [sum_add_distrib,← mul_sum]
  omega

end Orchard
