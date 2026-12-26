module

public import Orchard.Opposite

/-! Count regular triples spoiled only by an exceptional neighbour.
Charge a singleton twice and charge distinct neighbours separately. -/
@[expose] public section
noncomputable section
namespace Orchard.Sweep
open Finset
open scoped Classical
variable {P : Finset Point} (W : Sweep P) {x : Flag}

def rim := W.rough.filter W.system.Regular
def links := (fans P (exceptions P)).filter fun x => W.system.Regular (W.cross x).l

lemma links_at {l : Flat} (hl : l ∈ W.rim) :
    ∃ y : Flag, Flag.At P y ∧ y.l = l ∧ (W.cross y).l ∉ rich P 3 := by
  obtain ⟨hr,h⟩ := mem_filter.mp hl
  by_contra! no
  exact (mem_filter.mp hr).2 ⟨h,fun y e hy => no y hy e⟩

lemma mem_link (ha : Flag.At P x) (h : W.system.Regular x.l)
    (he : (W.cross x).l ∉ rich P 3) : W.cross x ∈ W.links :=
  mem_filter.mpr ⟨mem_fans.mpr ⟨mem_sdiff.mpr ⟨(W.crossAt ha).1,he⟩,
    (W.crossAt ha).2⟩,by rwa [cross_cross]⟩

lemma on_rim (hx : x ∈ W.links) : (W.cross x).l ∈ W.rim := by
  obtain ⟨hm,hr⟩ := mem_filter.mp hx
  obtain ⟨he,hp⟩ := mem_fans.mp hm
  have hy := W.crossAt (x := x) ⟨(mem_sdiff.mp he).1,hp⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hy.1,fun h => (mem_sdiff.mp he).2 ?_⟩,hr⟩
  have he' : (W.cross (W.cross x)).l ∈ rich P 3 := h.2 _ rfl hy
  rwa [cross_cross] at he'

def solo := W.links.filter fun x => W.sole (W.cross x)

lemma rim_count : 2*W.rim.card ≤ W.links.card + W.solo.card := by
  let S := W.solo
  let f (x : Flag) := (W.cross x).l
  have hS : S ⊆ W.links := filter_subset _ _
  have h₁ : 2*W.rim.card ≤ W.links.card + S.card := by
    have h (l) (hl : l ∈ W.rim) : 2 ≤ (W.links.filter fun y => f y = l).card +
        (S.filter fun y => f y = l).card := by
      obtain ⟨y,hy,rfl,hn⟩ := W.links_at hl
      have hr := (mem_filter.mp hl).2
      have hh := W.mem_link hy hr hn
      have he : f (W.cross y) = y.l := by simp [f]
      have hm : W.cross y ∈ W.links.filter fun z => f z = y.l :=
        mem_filter.mpr ⟨hh,he⟩
      by_cases hs : W.sole y
      · have ha : W.cross y ∈ S.filter fun z => f z = y.l :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨hh,by rwa [cross_cross]⟩,he⟩
        have := card_pos.mpr ⟨_,hm⟩
        have := card_pos.mpr ⟨_,ha⟩
        omega
      unfold sole at hs
      push Not at hs
      obtain ⟨z,hz,eq,hbad,ne⟩ := hs
      have hv : W.cross z ∈ W.links.filter fun t => f t = y.l :=
        mem_filter.mpr ⟨W.mem_link hz (by rwa [eq]) hbad,by simp [f,eq]⟩
      have := one_lt_card.mpr ⟨_,hv,_,hm,fun e => ne (W.cross_inj e)⟩
      omega
    have ha : Set.MapsTo f W.links W.rim := fun _ h => W.on_rim h
    have hb : Set.MapsTo f S W.rim := fun _ h => ha (hS h)
    have := sum_le_sum h
    rw [sum_const,smul_eq_mul,sum_add_distrib,← card_eq_sum_card_fiberwise ha,
      ← card_eq_sum_card_fiberwise hb] at this
    omega
  exact h₁

lemma rim_or_open (hn : 4 ≤ P.card) {l : Flat} (hl : l ∈ W.rough)
    (he : l ∈ rich P 3) :
    l ∈ W.rim ∨ ∃ x ∈ W.openCorners, x.l = l := by
  by_cases h : W.system.Regular l
  · exact .inl (mem_filter.mpr ⟨hl,h⟩)
  exact .inr (W.finite_corner he hn h)

lemma rim_rough (hn : 4 ≤ P.card) :
    (fans P W.rough).card ≤ (fans P (exceptions P)).card +
      6*(W.rim.card+W.openCorners.card) := by
  have hs : (fans P W.rough).card ≤ (fans P (exceptions P)).card +
      6*(W.rim ∪ W.openCorners.image Flag.l).card := by
    apply enlarge
    intro l hl he
    have hh : l ∈ rich P 3 := by_contra fun n => he (mem_sdiff.mpr ⟨(mem_filter.mp hl).1,n⟩)
    exact ⟨hh,mem_union.mpr ((W.rim_or_open hn hl hh).imp_right mem_image.mpr)⟩
  exact hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))) _)

lemma rim_ports {l : Flat} (hl : l ∈ W.rim) : (W.ports l).card ≤ 3 := by
  obtain ⟨y,hy,rfl,hn⟩ := W.links_at hl
  have h := W.exceptional_ports (mem_filter.mp (W.mem_link hy (mem_filter.mp hl).2 hn)).1
  rwa [cross_cross] at h

lemma boundary_ports (hy : x ∈ W.boundary) :
    x.l ∈ W.rough ∧ x ∈ W.ports x.l := by
  obtain ⟨hy,hp⟩ := mem_filter.mp hy
  obtain ⟨hr,ha⟩ := mem_fans.mp hy
  have ht : x.l ∈ rich P 3 := by
    have h₁ := W.crossAt (x := x) ⟨(mem_filter.mp hr).1,ha⟩
    have h₂ : (W.cross (W.cross x)).l ∈ rich P 3 := hp.2 _ rfl h₁
    simpa using h₂
  exact ⟨hr,mem_filter.mpr ⟨mem_fanAt.mpr ⟨rfl,ha⟩,ht,hp⟩⟩

lemma rim_boundary (hn : 4 ≤ P.card) :
    W.boundary.card ≤ 3*W.rim.card + 4*W.openCorners.card := by
  let B := W.rim.biUnion W.ports
  let C := W.openCorners.biUnion fun y => W.ports y.l
  have hb : B.card ≤ W.rim.card * 3 := card_biUnion_le.trans
    ((sum_le_card_nsmul _ _ 3 (fun _ h => W.rim_ports h)).trans (by simp))
  have hc : C.card ≤ W.openCorners.card * 4 := card_biUnion_le.trans
    ((sum_le_card_nsmul _ _ 4 (fun _ h => W.open_ports h)).trans (by simp))
  have hs : W.boundary ⊆ B ∪ C := by
    intro y hy
    obtain ⟨hr,hp⟩ := W.boundary_ports hy
    rcases W.rim_or_open hn hr (mem_filter.mp hp).2.1 with h|⟨x,hx,e⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨_,h,hp⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,e.symm ▸ hp⟩)
  have := (card_le_card hs).trans (card_union_le _ _)
  omega

end Orchard.Sweep
