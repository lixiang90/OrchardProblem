module

public import Orchard.Prices

/-! At an irregular triple, openings onto a good part of the arrangement
avoid both neighbours of every direction leading out to a non-triple.
Include ends in this count. -/
@[expose] public section
noncomputable section
namespace Orchard.Sweep
open Finset
open scoped Classical
variable {P : Finset Point} (W : Sweep P) {x : Flag} {l : Flat}

def blocked := (germs P).filter fun x => ¬ ((W.cross x).l ∈ rich P 3 ∧ (W.cross x).l ≠ x.l)

lemma blocked_at (h : x ∈ W.blocked) : Flag.At P x ∧ ¬ ((W.cross x).l ∈ rich P 3 ∧ (W.cross x).l ≠ x.l) :=
  ⟨mem_germs.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩

lemma blocked_exit (ht : l ∈ rich P 3) (hb : (atLine W.boundary l).card ≤ 4)
    (he : (atLine W.blocked l).Nonempty) (hs : (atLine W.boundary l).Nonempty) :
    (atLine W.boundary l).card + (atLine W.blocked l).card ≤ 4 := by
  let S := atLine W.boundary l
  let A := S ∪ S.image W.rot
  let B := A ∪ A.image W.rot
  let E := atLine W.blocked l
  have hS : S ⊆ fanAt P l := W.edge_fan.trans (filter_subset _ _)
  have hA : A ⊆ fanAt P l := union_subset hS (W.rotate_fan ht hS)
  have hB : B ⊆ fanAt P l := union_subset hA (W.rotate_fan ht hA)
  have hE : E ⊆ fanAt P l := by
    intro y hy
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    exact mem_fanAt.mpr ⟨e,by rw [← e]; exact (W.blocked_at hy).1.2⟩
  have hg {y} (hy : y ∈ S) : y ∈ W.interior := by
    have h₁ := (mem_filter.mp hy).1
    exact (W.left_patch (mem_germs.mp (show y ∈ germs P from by
      obtain ⟨hl,hp⟩ := mem_fans.mp (mem_filter.mp h₁).1
      exact mem_fans.mpr ⟨(mem_filter.mp hl).1,hp⟩)) (mem_filter.mp h₁).2).1
  have inside {y} (hy : y ∈ S) : Flag.At P y :=
    mem_germs.mp (mem_filter.mp (hg hy)).1
  have hf {y} (hy : y ∈ E) : Flag.At P y := (W.blocked_at (mem_filter.mp hy).1).1
  have hi : Disjoint B (E.image W.rot) := by
    apply disjoint_left.mpr
    intro z hz hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    have hn := (W.blocked_at (mem_filter.mp hy).1).2
    have finish (z) (hz : z ∈ S) := (mem_filter.mp (mem_filter.mp hz).1).2
    rcases mem_union.mp hz with ha|ha
    · rcases mem_union.mp ha with hb|hb
      · have hh := W.right_patch (hf hy) (finish _ hb)
        exact hn ⟨hh.2,fun e => W.not_interior (mem_ends.mpr ⟨hf hy,e⟩) hh.1⟩
      obtain ⟨u,hu,eq⟩ := mem_image.mp hb
      have e := rotInj (inside hu) (hf hy) eq
      subst u
      exact hn ⟨(finish _ hu).1.1,fun e => W.not_interior (mem_ends.mpr ⟨hf hy,e⟩) (hg hu)⟩
    obtain ⟨u,hu,eq⟩ := mem_image.mp ha
    have hau : Flag.At P u := ⟨by rw [(mem_fanAt.mp (hA hu)).1]; exact (mem_rich.mp ht).1,
      by rw [(mem_fanAt.mp (hA hu)).1]; exact (mem_fanAt.mp (hA hu)).2⟩
    have ey := rotInj hau (hf hy) eq
    subst u
    rcases mem_union.mp hu with hb|hb
    · exact hn ⟨(finish _ hb).1.1,fun e => W.not_interior (mem_ends.mpr ⟨hf hy,e⟩) (hg hb)⟩
    obtain ⟨u,hu,eu⟩ := mem_image.mp hb
    rw [← eu] at hn
    exact hn ⟨(W.left_patch (inside hu) (finish _ hu)).2,fun e => W.before_end (mem_ends.mpr ⟨W.rotAt (inside hu),e⟩) (hg hu)⟩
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

def free (l : Flat) := (fanAt P l).filter fun y => (W.cross y).l ∈ rich P 3 ∧ (W.cross y).l ≠ y.l

lemma free_card {l : Flat} (ht : l ∈ rich P 3) :
    (W.free l).card + (atLine W.blocked l).card = 6 := by
  have eq : atLine W.blocked l =
      (fanAt P l).filter fun y => ¬ ((W.cross y).l ∈ rich P 3 ∧ (W.cross y).l ≠ y.l) := by
    ext y
    simp only [atLine,blocked,mem_filter,mem_fanAt,mem_germs,Flag.At]
    have := (mem_rich.mp ht).1
    grind
  rw [eq,free,card_filter_add_card_filter_not,card_fanAt,(mem_rich.mp ht).2]

def discount (x : Flag) : ℕ :=
  if x.l ∈ rich P 2 ∧ (W.cross x).l ∈ rich P 3 ∧ ¬ W.system.Regular (W.cross x).l then
    if 2 ≤ (W.free (W.cross x).l).card then 9 else
    if 1 ≤ (W.free (W.cross x).l).card then 6 else 0
  else 0

def back (l : Flat) := ∑ x ∈ fanAt P l, W.discount (W.cross x)
def front (l : Flat) := ∑ x ∈ fanAt P l, W.discount x

lemma end_not_free (ht : l ∈ rich P 3) (hy : x ∈ atLine W.ends l) :
    x ∈ atLine W.blocked l ∧ W.discount (W.cross x) = 0 := by
  obtain ⟨hx,e⟩ := mem_filter.mp hy
  obtain ⟨ha,he⟩ := mem_ends.mp hx
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_germs.mpr ha,fun hh => hh.2 he⟩,e⟩,?_⟩
  have hn : (W.cross x).l ∉ rich P 2 := by
    rw [he,e]
    exact fun h => by have := (mem_rich.mp h).2; have := (mem_rich.mp ht).2; omega
  simp [discount,hn]

lemma back_cost (ht : l ∈ rich P 3) :
    let f := (W.free l).card
    let j := (atLine W.ends l).card
    let m := (atLine W.blocked l).card
    j ≤ m ∧ W.back l ≤ (if 2 ≤ f then 9 else if 1 ≤ f then 6 else 0) * (m-j) := by
  let S := atLine W.blocked l
  let E := atLine W.ends l
  let k := if 2 ≤ (W.free l).card then 9 else if 1 ≤ (W.free l).card then 6 else 0
  have hsub : E ⊆ S := fun _ hx => (W.end_not_free ht hx).1
  refine ⟨card_le_card hsub,?_⟩
  have hf : S ⊆ fanAt P l := by
    intro y hy
    obtain ⟨h,e⟩ := mem_filter.mp hy
    exact mem_fanAt.mpr ⟨e,by rw [← e]; exact (W.blocked_at h).1.2⟩
  have hi : S \ E ⊆ fanAt P l := sdiff_subset.trans hf
  have hh : W.back l = ∑ x ∈ S \ E, W.discount (W.cross x) := by
    symm
    apply sum_subset hi
    intro y hy hn
    obtain ⟨e,ha⟩ := mem_fanAt.mp hy
    by_cases he : y ∈ E
    · exact (W.end_not_free ht he).2
    have hh : (W.cross y).l ∉ rich P 2 := by
      intro h
      have hx : Flag.At P y := ⟨e.symm ▸ (mem_rich.mp ht).1,e.symm ▸ ha⟩
      exact hn (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_germs.mpr hx,fun h' =>
        by have := (mem_rich.mp h).2; have := (mem_rich.mp h'.1).2; omega⟩,e⟩,he⟩)
    simp [discount,hh]
  have hu := sum_le_card_nsmul (S \ E) (fun x => W.discount (W.cross x)) k
    (fun x hx => by
      have e := (mem_fanAt.mp (hi hx)).1
      simp only [discount,cross_cross,e]
      split
      · exact le_rfl
      exact Nat.zero_le _)
  rw [hh]
  rw [smul_eq_mul,card_sdiff_of_subset hsub,mul_comm] at hu
  exact hu

lemma weighted_exit (h : Competitive P) (hn : 4 ≤ P.card) (ht : l ∈ rich P 3) :
    6*((atLine W.boundary l).card + (atLine W.gates l).card) +
      8*(atLine W.ends l).card + W.back l ≤
        24*mark W.rim l + 36*(atLine W.openCorners l).card := by
  have he := W.ends_at h hn l
  rw [(mem_rich.mp ht).2] at he
  by_cases reg : W.system.Regular l
  · have hb : W.back l = 0 := by
      apply sum_eq_zero
      intro x hx
      simp [discount,(mem_fanAt.mp hx).1,reg]
    have hz : (atLine W.ends l).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hy,e⟩ := mem_filter.mp hy
      exact reg.ne e (mem_ends.mp hy).1 (mem_ends.mp hy).2
    by_cases hh : l ∈ W.rough
    · have hv : mark W.rim l = 1 := ite_eq_left (mem_filter.mpr ⟨hh,reg⟩)
      have hr := (card_le_card (W.edge_fan (l := l))).trans
        (W.rim_ports (mem_filter.mpr ⟨hh,reg⟩))
      have := W.gate_cap ht (by omega)
      omega
    have hr : (atLine W.boundary l).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hy,e⟩ := mem_filter.mp hy
      exact hh (e ▸ (W.boundary_ports hy).1)
    have := W.gate_cap ht (by omega)
    omega
  obtain ⟨y,hy,ey⟩ := W.finite_corner ht hn reg
  have hu : 0 < (atLine W.openCorners l).card := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,ey⟩⟩
  have hr : (atLine W.boundary l).card ≤ 4 := (card_le_card (W.edge_fan (l := l))).trans (by rw [← ey]; exact W.open_ports hy)
  have hg := W.gate_cap ht hr
  have hf := W.free_card ht
  obtain ⟨hj,hb⟩ := W.back_cost ht
  have hx : (atLine W.boundary l).card = 0 ∨
      (atLine W.boundary l).card + (atLine W.blocked l).card ≤ 4 := by
    by_cases h₁ : (atLine W.boundary l).Nonempty
    · by_cases h₂ : (atLine W.blocked l).Nonempty
      · exact .inr (W.blocked_exit ht hr h₂ h₁)
      rw [not_nonempty_iff_eq_empty.mp h₂,card_empty]
      omega
    exact .inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h₁))
  split_ifs at hb <;> omega

end Orchard.Sweep
