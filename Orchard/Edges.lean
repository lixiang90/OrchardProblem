module

public import Orchard.Gates

/-! Ends and exits to good patches cannot coincide or be neighbours
in the cyclic order. Charge the remaining two types of run starts. -/
@[expose] public section
noncomputable section
namespace Orchard.Sweep
open Finset
open scoped Classical
variable {P : Finset Point} (W : Sweep P) {x : Flag} {l : Flat}

lemma ends_at (h : Competitive P) (hn : 4 ≤ P.card) (l : Flat) :
    (atLine W.ends l).card ≤ (onLine P l).card := by
  apply card_le_card_of_injOn Flag.p
  · intro y hy
    obtain ⟨he,e⟩ := mem_filter.mp hy
    rw [← e]
    exact (mem_ends.mp he).1.2
  intro y hy z hz he
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  obtain ⟨hz,ez⟩ := mem_filter.mp hz
  rcases same_germ (ey.trans ez.symm) he with e|e
  · exact e
  exact (W.no_double_end h hn hz (e ▸ hy)).elim

lemma not_interior (hx : x ∈ W.ends) : x ∉ W.interior := by
  intro h
  have e := (mem_ends.mp hx).2
  have eq : W.rot (W.T (W.T x)) = W.cross x := closed_iff.mpr (mem_filter.mp h).2.1
  exact (mem_filter.mp h).2.2.2.2 (by rw [← W.rot_l (W.T (W.T x)),eq,e])

lemma before_end (hx : W.rot x ∈ W.ends) : x ∉ W.interior := by
  intro h
  exact (mem_filter.mp h).2.2.1 (mem_ends.mp hx).2.symm

lemma ordinary_open (h : Competitive P) (hn : 4 ≤ P.card) (ht : l ∈ rich P 2)
    (he : (atLine W.ends l).Nonempty) : 1 ≤ (atLine W.openCorners l).card := by
  obtain ⟨y,hy'⟩ := he
  obtain ⟨hy,ey⟩ := mem_filter.mp hy'
  subst l
  have ha := (mem_ends.mp hy).1
  have eq : W.rot (W.rot y.o) = y := by rw [W.rot2 ha.o' ht,Flag.oo]
  apply card_pos.mpr
  by_cases hh : W.rot y.o ∈ W.ends
  · exact ⟨y.o,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr
      ⟨mem_germs.mpr ha.o',W.before_end hh⟩,W.no_double_end h hn hy⟩,rfl⟩⟩
  exact ⟨W.rot y.o,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr
    ⟨mem_germs.mpr (W.rotAt ha.o'),W.before_end (by rwa [eq])⟩,hh⟩,rfl⟩⟩

lemma edge_fan : atLine W.boundary l ⊆ W.ports l := by
  intro y hy
  obtain ⟨hb,e⟩ := mem_filter.mp hy
  rw [← e]
  exact (W.boundary_ports hb).2

lemma edge_exclusion (ht : l ∈ rich P 3) (hb : (atLine W.boundary l).card ≤ 4)
    (he : (atLine W.ends l).Nonempty) (hs : (atLine W.boundary l).Nonempty) :
    (atLine W.boundary l).card + (atLine W.ends l).card ≤ 4 := by
  let S := atLine W.boundary l
  let A := S ∪ S.image W.rot
  let B := A ∪ A.image W.rot
  let E := atLine W.ends l
  have hS : S ⊆ fanAt P l := W.edge_fan.trans (filter_subset _ _)
  have hA : A ⊆ fanAt P l := union_subset hS (W.rotate_fan ht hS)
  have hB : B ⊆ fanAt P l := union_subset hA (W.rotate_fan ht hA)
  have hE : E ⊆ fanAt P l := by
    intro y hy
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    exact mem_fanAt.mpr ⟨e,by rw [← e]; exact (mem_ends.mp hy).1.2⟩
  have hg {y} (hy : y ∈ S) : y ∈ W.interior := by
    have h₁ := (mem_filter.mp hy).1
    exact (W.left_patch (mem_germs.mp (show y ∈ germs P from by
      obtain ⟨hl,hp⟩ := mem_fans.mp (mem_filter.mp h₁).1
      exact mem_fans.mpr ⟨(mem_filter.mp hl).1,hp⟩)) (mem_filter.mp h₁).2).1
  have inside {y} (hy : y ∈ S) : Flag.At P y :=
    mem_germs.mp (mem_filter.mp (hg hy)).1
  have hf {y} (hy : y ∈ E) : Flag.At P y := (mem_ends.mp (mem_filter.mp hy).1).1
  have hi : Disjoint B (E.image W.rot) := by
    apply disjoint_left.mpr
    intro z hz hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    have hn := (mem_filter.mp hy).1
    rcases mem_union.mp hz with ha|ha
    · rcases mem_union.mp ha with hb|hb
      · exact W.not_interior hn (W.right_patch (hf hy)
          (mem_filter.mp (mem_filter.mp hb).1).2).1
      obtain ⟨u,hu,eq⟩ := mem_image.mp hb
      exact W.not_interior hn ((rotInj (inside hu) (hf hy) eq) ▸ hg hu)
    obtain ⟨u,hu,eq⟩ := mem_image.mp ha
    have hau : Flag.At P u := ⟨by rw [(mem_fanAt.mp (hA hu)).1]; exact (mem_rich.mp ht).1,
      by rw [(mem_fanAt.mp (hA hu)).1]; exact (mem_fanAt.mp (hA hu)).2⟩
    have ey := rotInj hau (hf hy) eq
    subst u
    rcases mem_union.mp hu with hb|hb
    · exact W.not_interior hn (hg hb)
    obtain ⟨u,hu,eu⟩ := mem_image.mp hb
    exact W.before_end (eu.symm ▸ hn) (hg hu)
  have heq : (E.image W.rot).card = E.card :=
    card_image_iff.mpr (fun _ hu _ hv e => rotInj (hf hu) (hf hv) e)
  have hc := card_le_card (union_subset hB (W.rotate_fan ht hE))
  rw [card_union_of_disjoint hi,heq,card_fanAt,(mem_rich.mp ht).2] at hc
  have h₁ : S.card < A.card := W.grow ht hS hs (by change (atLine W.boundary l).card < 6; omega)
  have h₂ : 0 < E.card := card_pos.mpr he
  have h₃ : A.card ≤ B.card := card_le_card subset_union_left
  have h₄ : A.card < B.card := W.grow ht hA (hs.mono subset_union_left) (by omega)
  change S.card + E.card ≤ 4
  omega

def mark (S : Finset Flat) (l : Flat) : ℕ := if l ∈ S then 1 else 0

lemma edge_cost (h : Competitive P) (hn : 4 ≤ P.card) (hl : l ∈ spanned P) :
    let r := (atLine W.boundary l).card
    let g := (atLine W.gates l).card
    let e := (atLine W.ends l).card
    let u := (atLine W.openCorners l).card
    let v := mark W.rim l
    let a := (atLine (fans P (exceptions P)) l).card
    let o := mark (rich P 2) l
    r + e + 4*o ≤ 3*v + 4*u + a ∧
      3*(r+g) + 5*e + 20*o ≤ 12*v + 18*u + 5*a := by
  intro r g e u v a o
  have he : e ≤ (onLine P l).card := W.ends_at h hn l
  have hg : g ≤ r := card_le_card (filter_subset_filter _ (filter_subset _ _))
  have hr : r ≤ (W.ports l).card := card_le_card W.edge_fan
  by_cases ht : l ∈ rich P 3
  · have ho : o = 0 := ite_eq_right (fun h => by have := (mem_rich.mp h).2; have := (mem_rich.mp ht).2; omega)
    have hj := (mem_rich.mp ht).2
    by_cases hreg : W.system.Regular l
    · have hz : e = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨hy,ey⟩ := mem_filter.mp hy
        exact hreg.ne ey (mem_ends.mp hy).1 (mem_ends.mp hy).2
      by_cases hh : l ∈ W.rough
      · have hrim : l ∈ W.rim := mem_filter.mpr ⟨hh,hreg⟩
        have hv : v = 1 := ite_eq_left hrim
        have hr' : r ≤ 3 := hr.trans (W.rim_ports hrim)
        have hg' : g ≤ r-2 := W.gate_cap ht (by change r ≤ 4; omega)
        omega
      have hr' : r = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨hy,ey⟩ := mem_filter.mp hy
        exact hh (ey ▸ (W.boundary_ports hy).1)
      omega
    obtain ⟨y,hy,ey⟩ := W.finite_corner ht hn hreg
    have hu : 0 < u := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,ey⟩⟩
    have hr' : r ≤ 4 := hr.trans (by rw [← ey]; exact W.open_ports hy)
    have hg' : g ≤ r-2 := W.gate_cap ht hr'
    by_cases h₁ : 0 < e
    · by_cases h₂ : 0 < r
      · have h₃ : r+e ≤ 4 := W.edge_exclusion ht hr' (card_pos.mp h₁) (card_pos.mp h₂)
        omega
      omega
    omega
  have ha : a = 2*(onLine P l).card := by
    have he : atLine (fans P (exceptions P)) l = fanAt P l := by
      ext y
      simp only [atLine,mem_filter,mem_fans,mem_fanAt]
      have hi : l ∈ exceptions P := mem_sdiff.mpr ⟨hl,ht⟩
      grind
    exact (congrArg card he).trans (card_fanAt _ _)
  have hz : r = 0 := by
    have hv : W.ports l = ∅ := by simp [ports,ht]
    rw [hv,card_empty] at hr
    omega
  by_cases hd : l ∈ rich P 2
  · have ho : o = 1 := ite_eq_left hd
    have := (mem_rich.mp hd).2
    by_cases h₁ : 0 < e
    · have hu : 1 ≤ u := W.ordinary_open h hn hd (card_pos.mp h₁)
      omega
    omega
  have ho : o = 0 := ite_eq_right hd
  omega

end Orchard.Sweep
