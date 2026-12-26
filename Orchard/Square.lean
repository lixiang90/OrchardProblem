module

public import Orchard.Rim

/-! A double crossing surrounded by four triangles, with all four
neighbours triple, has at most one regular neighbour. -/
@[expose] public section
noncomputable section
namespace Orchard.Sweep
open Finset
open scoped Classical
variable {P : Finset Point} (W : Sweep P) {x : Flag} {l : Flat}

lemma adjacent_triples (ha : Flag.At P x) (ht : x.l ∈ rich P 2)
    (hr : W.system.Regular (W.cross x).l) (hb : W.system.Regular (W.T x).l)
    (hv : (W.T x.o).l ∈ rich P 3) (hc : (W.cross x.o).l ∈ rich P 3)
    (h₁ : W.rot (W.T (W.T (W.rot x))) = W.cross (W.rot x))
    (h₂ : W.rot (W.T (W.T x.o)) = W.cross x.o) : False := by
  have f (y : Flag) (hy : Flag.At P y)
      (_ht : y.l ∈ rich P 2) (he : W.rot (W.T (W.T y)) = W.cross y)
      (hg : (W.cross y).l ∈ rich P 3) :
      W.rot (W.T y) = W.cross (W.rot (W.rot (W.cross y))).o := by
    have hk : W.rot (W.rot (W.rot (W.cross y))).o = W.cross y := by
      rw [show ∀ t, W.rot (Flag.o t) = (W.rot t).o from W.system.ro,
        W.rot3 (W.crossAt hy) hg,Flag.oo]
    have h := rotInj (W.TAt (W.TAt hy)) (W.rotAt (W.rotAt (W.crossAt hy))).o'
      (he.trans hk.symm)
    have eq := congrArg W.cross h
    rw [T,cross_cross] at eq
    exact eq
  have hf := W.wing ha ht hr hv
  rw [f x.o ha.o' ht h₂ hc] at hf
  have hg := W.regular_face (W.rotAt (W.TAt ha)).o' hb
  have eq := f (W.rot x) (W.rotAt ha) ht h₁ hb.1
  have hv' : W.T (W.rot x) = W.cross x.o := by rw [T,W.rot2 ha ht]
  rw [hv'] at eq
  change W.rot (W.cross x.o) = W.cross (W.rot (W.rot (W.T x))).o at eq
  change W.rot (W.cross (W.rot (W.cross (W.rot (W.rot (W.T x)).o)))) =
    W.cross (W.rot (W.T x)).o at hg
  rw [show ∀ t, W.rot (Flag.o t) = (W.rot t).o from W.system.ro,← eq,
    (W.flank ha ht hr).1] at hg
  exact W.clash ha hr hf hg

/-- Two consecutive double crossings cannot share triangles on both sides.
Otherwise both triangles would have the same third vertex. -/
lemma double_gap (ha : Flag.At P x) (ht : x.l ∈ rich P 2)
    (hb : (W.cross x).l ∈ rich P 2)
    (hi : ∀ y : Flag, Flag.At P y → y.l = x.l → y ∈ W.interior) : False := by
  let b := W.T x
  let d := W.T x.o
  have he : W.rot (W.T (W.T x)) = W.cross x := closed_iff.mpr (mem_filter.mp (hi x ha rfl)).2.1
  have h₁ := rotInj (W.TAt (W.TAt ha)) (W.rotAt (W.crossAt ha).o')
    (he.trans (by rw [W.rot2 (W.crossAt ha).o' hb,Flag.oo]))
  have h₂ : W.rot (W.T (W.T (W.rot x.o))) = W.cross (W.rot x.o) :=
    closed_iff.mpr (mem_filter.mp (hi _ (W.rotAt ha.o') rfl)).2.1
  have hu : W.T (W.rot x.o) = W.cross x := by rw [T,W.rot2 ha.o' ht,Flag.oo]
  rw [hu] at h₂
  have hp : (W.rot b).p = (W.T (W.cross x)).p := by
    have hh := congrArg Flag.p h₁
    rw [T,cross_p,show ∀ t, W.rot (Flag.o t) = (W.rot t).o from W.system.ro,Flag.op] at hh
    simpa only [b,T,cross_p] using hh
  have hl : (W.T (W.cross x)).l = d.l := by rw [← W.rot_l (W.T (W.cross x)),h₂]; rfl
  have hq : b.p = d.p := by simp [b,d,T,show ∀ t, W.rot (Flag.o t) = (W.rot t).o from W.system.ro]
  have nb : b.p ≠ (W.rot b).p := (W.spec (W.TAt ha).1 (W.TAt ha).2).ne (W.TAt ha).1
  have hj := join_eq (W.TAt ha).1 (mem_onLine.mp (W.TAt ha).2).2
    (mem_onLine.mp (W.rotAt (W.TAt ha)).2).2 nb
  have hk : (W.rot b).p ∈ d.l := by
    rw [hp,← hl]
    exact (mem_onLine.mp (W.TAt (W.crossAt ha)).2).2
  have hn : b.p ∈ d.l := by rw [hq]; exact (mem_onLine.mp (W.TAt ha.o').2).2
  have h₃ := join_eq (W.TAt ha.o').1 hn hk nb
  have ne : (W.cross (W.rot x)).l ≠ (W.rot x).l :=
    (mem_filter.mp (hi _ ha rfl)).2.2.1.symm
  have sep : (W.cross (W.rot x).o).l ≠ (W.cross (W.rot x)).l := W.system.sep (W.rotAt ha) ne
  rw [← show W.rot x.o = (W.rot x).o from W.system.ro x] at sep
  exact sep (h₃.symm.trans hj)


def square (l : Flat) := ∀ y : Flag, Flag.At P y → y.l = l →
  y ∈ W.interior ∧ (W.cross y).l ∈ rich P 3

lemma four_flags (ha : Flag.At P x) (ht : x.l ∈ rich P 2) {y : Flag}
    (hy : Flag.At P y) (e : y.l = x.l) :
    y = x ∨ y = x.o ∨ y = W.rot x ∨ y = (W.rot x).o := by
  have hp := hy.2
  have he : onLine P x.l = {x.p,(W.rot x).p} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset ha.2
      (singleton_subset_iff.mpr (W.rotAt ha).2))
    rw [(mem_rich.mp ht).2]
    have hn : x.p ≠ (W.rot x).p := (W.spec ha.1 ha.2).ne ha.1
    simp [hn]
  rw [e,he,mem_insert,mem_singleton] at hp
  rcases hp with h|h
  · exact (same_germ e h).imp_right Or.inl
  exact .inr (.inr (same_germ (x := W.rot x) e h))

lemma square_next (ha : Flag.At P x) (ht : x.l ∈ rich P 2)
    (hs : W.square x.l) (h : W.system.Regular (W.cross x).l)
    (hr : W.system.Regular (W.cross (W.rot x)).l) : False := by
  have cl (y) (hy : Flag.At P y) (e : y.l = x.l) :
      W.rot (W.T (W.T y)) = W.cross y := closed_iff.mpr (mem_filter.mp (hs y hy e).1).2.1
  exact W.adjacent_triples ha ht h hr (hs _ (W.rotAt ha.o') rfl).2
    (hs _ ha.o' rfl).2 (cl _ (W.rotAt ha) rfl) (cl _ ha.o' rfl)

lemma square_one (ht : l ∈ rich P 2) (hs : W.square l) :
    ((W.links).filter fun y => y.l = l).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hm,e⟩ := mem_filter.mp hx
  obtain ⟨hn,f⟩ := mem_filter.mp hy
  subst l
  have ha : Flag.At P x := ⟨(mem_rich.mp ht).1,(mem_fans.mp (mem_filter.mp hm).1).2⟩
  have hb : Flag.At P y := ⟨by rw [f]; exact (mem_rich.mp ht).1,(mem_fans.mp (mem_filter.mp hn).1).2⟩
  have hr := (mem_filter.mp hm).2
  have ho := (mem_filter.mp hn).2
  rcases W.four_flags ha ht hb f with e|e|e|e
  · exact e.symm
  · rw [e] at ho
    exact (W.opposite_triples ha ht hr ho (hs _ (W.rotAt ha) rfl).2
      (hs _ (W.rotAt ha.o') rfl).2).elim
  · rw [e] at ho
    exact (W.square_next ha ht hs hr ho).elim
  have hh : W.rot y = x := by
    rw [e,show W.rot (W.rot x).o = (W.rot (W.rot x)).o from W.system.ro _,W.rot2 ha ht,Flag.oo]
  exact (W.square_next hb (by rwa [f]) (by rwa [f]) ho (by rwa [hh])).elim

end Orchard.Sweep
