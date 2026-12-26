module

public import Orchard.Horizon

/-! A double crossing cannot have regular triples on opposite sides
when one of them has only this one exceptional neighbour. The two
outer triangles would force a pair of wires to meet at both ends. -/
@[expose] public section
noncomputable section
namespace Orchard.Sweep
open Finset
open scoped Classical
variable {P : Finset Point} (W : Sweep P) {x : Flag}

lemma rot2 (ha : Flag.At P x) (ht : x.l ∈ rich P 2) : W.rot (W.rot x) = x.o := by
  rcases x with ⟨l,p,d⟩
  let q := W.succ l p
  have a : W.Succ l p q := W.spec ha.1 ha.2
  have b : W.Succ l q (W.succ l q) := W.spec ha.1 a.1
  have ne := a.ne ha.1
  have he : onLine P l = {p,q} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset ha.2 (singleton_subset_iff.mpr a.1))
    rw [show (onLine P l).card = 2 from (mem_rich.mp ht).2]
    simp [ne]
  have eq : W.succ l q = p := by
    have h := b.1
    rw [he,mem_insert,mem_singleton] at h
    exact h.resolve_right (b.ne ha.1).symm
  obtain ⟨s,hs,hu⟩ := W.extremes (mem_rich.mp ht).1 false
  have hn : W.Upper l p → ¬ W.Upper l q :=
    fun hp hq => ne (Extreme.uniq hp hq ha.2 a.1)
  change s ∈ onLine P l at hs
  rw [he,mem_insert,mem_singleton] at hs
  change W.Upper l s at hu
  change (⟨l,W.succ l q,if W.Upper l q then !(if W.Upper l p then !d else d)
      else (if W.Upper l p then !d else d)⟩ : Flag) = ⟨l,p,!d⟩
  rw [eq]
  rcases hs with rfl|rfl
  · simp [hu,hn hu]
  · simp [hu,mt hn (not_not.mpr hu)]

lemma separated (h : (W.cross x).l ≠ x.l) :
    (W.cross x.o).l ≠ (W.cross (W.cross x).o).l := by
  have step (y : Flag) : W.t y.dir y.l ≤ W.t y.dir (W.cross y).l := by
    by_cases e : (W.cross y).l = y.l
    · rw [e]
    exact (cross_step e).lt.le
  have ha := step x.o
  have hb := step (W.cross x).o
  change W.t (!x.dir) x.l ≤ W.t (!x.dir) (W.cross x.o).l at ha
  change W.t (!(W.cross x).dir) (W.cross x).l ≤ W.t (!(W.cross x).dir) _ at hb
  rw [cross_dir h,Bool.not_not] at hb
  rw [t_not,t_not,neg_le_neg_iff] at ha
  exact (ha.trans_lt ((cross_step h).lt.trans_le hb)).ne ∘ congrArg (W.t x.dir)

def sole (y : Flag) : Prop :=
  ∀ z : Flag, Flag.At P z → z.l = y.l → (W.cross z).l ∉ rich P 3 → z = y

lemma regular_face (ha : Flag.At P x) (h : W.system.Regular x.l) :
    W.rot (W.cross (W.rot (W.cross (W.rot x)))) = W.cross x := (h.2 x rfl ha).2

/-- Read the two triangles on the sides of the edge from the double crossing. -/
lemma flank (ha : Flag.At P x) (ht : x.l ∈ rich P 2)
    (h : W.system.Regular (W.cross x).l) :
    W.rot (W.T x) = W.cross (W.rot (W.rot (W.cross x))).o ∧
    W.rot (W.T (W.cross x)) = W.T x.o := by
  have hb := W.crossAt ha
  have hr := W.rot3 hb h.1
  constructor
  · have he := W.regular_face (W.rotAt (W.rotAt hb)).o' h
    rw [show W.rot (W.rot (W.rot (W.cross x))).o = W.cross x by
      rw [show ∀ t, W.rot (Flag.o t) = (W.rot t).o from W.system.ro,hr,Flag.oo],cross_cross] at he
    exact he
  have he := W.regular_face hb h
  rw [cross_cross] at he
  have eq : W.rot (W.rot x.o) = x := by rw [W.rot2 ha.o' ht,Flag.oo]
  have hh := rotInj (W.crossAt (W.rotAt (W.TAt hb))) (W.rotAt ha.o') (he.trans eq.symm)
  have hv := congrArg W.cross hh
  rw [cross_cross] at hv
  exact hv

/-- The outer triangle opposite the double crossing. -/
lemma wing (ha : Flag.At P x) (ht : x.l ∈ rich P 2)
    (h : W.system.Regular (W.cross x).l) (hd : (W.T x.o).l ∈ rich P 3) :
    W.rot (W.cross (W.rot (W.rot (W.cross x)))) = W.cross (W.rot (W.T x.o)).o := by
  have hb := W.crossAt ha
  have hv := (W.flank ha ht h).2
  have hc := W.regular_face (W.rotAt hb) h
  have e := W.rot3 (W.TAt hb) (by rw [← W.rot_l (W.T (W.cross x)),hv]; exact hd)
  have hr : W.rot (W.rot (W.T x.o)).o = W.T (W.cross x) := by
    rw [← hv,show ∀ t, W.rot (Flag.o t) = (W.rot t).o from W.system.ro,e,Flag.oo]
  have hh := rotInj (W.crossAt (W.rotAt (W.crossAt (W.rotAt (W.rotAt hb)))))
    (W.rotAt (W.TAt ha.o')).o' (hc.trans hr.symm)
  have hh' := congrArg W.cross hh
  rw [cross_cross] at hh'
  exact hh'

lemma clash (ha : Flag.At P x) (hr : W.system.Regular (W.cross x).l)
    (hf : W.rot (W.cross (W.rot (W.rot (W.cross x)))) =
      W.cross (W.cross (W.rot (W.rot (W.cross x.o))).o).o)
    (hg : W.rot (W.cross (W.rot (W.rot (W.cross x.o)))) =
      W.cross (W.cross (W.rot (W.rot (W.cross x))).o).o) : False := by
  have hb := W.crossAt ha
  let a := W.rot (W.rot (W.cross x))
  let b := W.rot (W.rot (W.cross x.o))
  have aa : Flag.At P a := W.rotAt (W.rotAt hb)
  have ab : Flag.At P b := W.rotAt (W.rotAt (W.crossAt ha.o'))
  change W.rot (W.cross a) = W.cross (W.cross b.o).o at hf
  change W.rot (W.cross b) = W.cross (W.cross a.o).o at hg
  have eq₁ : (W.rot (W.cross a)).p = b.p := by rw [hf]; simp
  have eq₂ : (W.rot (W.cross b)).p = a.p := by rw [hg]; simp
  have ne : a.p ≠ b.p := by
    have he := (W.spec (W.crossAt aa).1 (W.crossAt aa).2).ne (W.crossAt aa).1
    change (W.cross a).p ≠ (W.rot (W.cross a)).p at he
    rwa [cross_p,eq₁] at he
  have on₁ := (mem_onLine.mp (W.rotAt (W.crossAt aa)).2).2
  have on₂ := (mem_onLine.mp (W.rotAt (W.crossAt ab)).2).2
  rw [eq₁,rot_l] at on₁
  rw [eq₂,rot_l] at on₂
  have ja := join_eq (W.crossAt aa).1
    (show a.p ∈ (W.cross a).l by simpa only [cross_p] using (mem_onLine.mp (W.crossAt aa).2).2)
    on₁ ne
  have jb := join_eq (W.crossAt ab).1 on₂
    (show b.p ∈ (W.cross b).l by simpa only [cross_p] using (mem_onLine.mp (W.crossAt ab).2).2) ne
  have sep := W.separated (hr.ne (x := a.o) rfl aa.o')
  rw [Flag.oo,← hg,rot_l] at sep
  exact sep (ja.symm.trans jb)

lemma opposite_triples (ha : Flag.At P x) (ht : x.l ∈ rich P 2)
    (hr : W.system.Regular (W.cross x).l) (ho : W.system.Regular (W.cross x.o).l)
    (hu : (W.T x).l ∈ rich P 3) (hv : (W.T x.o).l ∈ rich P 3) : False := by
  have hf := W.wing ha ht hr hv
  have hg := W.wing ha.o' ht ho (by rwa [Flag.oo])
  rw [Flag.oo] at hg
  have he := (W.flank ha ht hr).1
  have he' := (W.flank ha.o' ht ho).1
  rw [he'] at hf
  rw [he] at hg
  exact W.clash ha hr hf hg

lemma opposite_obstruction (ha : Flag.At P x) (ht : x.l ∈ rich P 2)
    (hr : W.system.Regular (W.cross x).l) (hs : W.sole (W.cross x))
    (ho : W.system.Regular (W.cross x.o).l) : False := by
  have hb := W.crossAt ha
  have hv : (W.T x.o).l ∈ rich P 3 := by
    rw [← (W.flank ha ht hr).2,rot_l]
    exact by_contra fun n => W.rot_ne hb (hs _ (W.rotAt hb) rfl n).symm
  have hu : (W.T x).l ∈ rich P 3 := by
    rw [← W.rot_l (W.T x),(W.flank ha ht hr).1]
    by_contra hn
    have he := hs _ (W.rotAt (W.rotAt hb)).o' rfl hn
    have h₁ := congrArg W.rot he
    rw [show ∀ t, W.rot (Flag.o t) = (W.rot t).o from W.system.ro,W.rot3 hb hr.1,Flag.oo] at h₁
    exact W.rot_ne hb h₁
  exact W.opposite_triples ha ht hr ho hu hv

end Orchard.Sweep
