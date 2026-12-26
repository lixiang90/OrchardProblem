module

public import Orchard.Crossing

/-! Assign a simultaneous hit to the lower-slope side only. The opposite
side is strict, enough to identify the wire and close the triangle. -/
@[expose] public section
noncomputable section
namespace Orchard.Sweep
open Finset
open scoped Classical
variable {P : Finset Point} (W : Sweep P)

/-- At least one of the two rays meets a later vertex. The value assigned
to an open end need only be strictly larger than the other arrival time. -/
def Live (x : Flag) : Prop :=
  Flag.At P x ∧ ¬ W.Upper x.l x.p ∧ ((W.cross x).l ≠ x.l ∨ (W.T x).l ≠ x.l)
def first (x : Flag) :=
  if (W.cross x).l = x.l then W.t x.dir (W.T x).l + 1 else W.t x.dir (W.cross x).l
def second (x : Flag) :=
  if (W.T x).l = x.l then W.t x.dir (W.cross x).l + 1 else W.t x.dir (W.T x).l

variable {W} {x y f : Flag} {a b c m n : Flat} {q : Point} {d : Bool}

lemma rot_dir {x : Flag} (n : ¬ W.Upper x.l x.p) : (W.rot x).dir = x.dir :=
  ite_eq_right n
lemma rot_max {x : Flag} (h : W.Upper x.l x.p) : (W.rot x).dir = !x.dir :=
  ite_eq_left h

lemma Live.left_hit (h : W.Live x) (lt : W.first x ≤ W.second x) :
    (W.cross x).l ≠ x.l := by
  intro e
  have n := h.2.2.resolve_left (not_not.mpr e)
  norm_num [first,second,e,n] at lt

lemma Live.right_hit (h : W.Live x) (lt : W.second x ≤ W.first x) :
    (W.T x).l ≠ x.l := by
  intro e
  have n := h.2.2.resolve_right (not_not.mpr e)
  norm_num [first,second,e,n] at lt

lemma Live.right (h : W.Live x) (n : (W.T x).l ≠ x.l) :
    W.Step x.dir (W.rot x).p x.l (W.T x).l := by
  have hs := cross_step (show (W.cross (W.rot x)).l ≠ (W.rot x).l from n)
  rw [rot_dir h.2.1] at hs
  exact hs

lemma Live.no_right (h : W.Live x) (n : (W.T x).l = x.l) :
    ¬ ∃ b, W.Step x.dir (W.rot x).p x.l b := by
  have hn := cross_none.mp (show (W.cross (W.rot x)).l = (W.rot x).l from n)
  rw [rot_dir h.2.1] at hn
  exact hn

lemma Live.low (h : W.Live x) (lt : W.first x ≤ W.second x) :
    W.Lower (W.cross x).l (W.cross x).p ∧
      W.Nearest (W.cross x).l x.dir true (W.cross x).p (W.rot x).p (W.first x < W.second x) := by
  rw [cross_p]
  have hn := h.left_hit lt
  have g : W.Gap x.l true x.p (W.rot x).p := (W.spec h.1.1 h.1.2).gap h.2.1
  by_cases e : (W.T x).l = x.l
  · exact wedge_end g (cross_step hn) (W.rotAt h.1).2 (h.no_right e)
  simp only [first,second,ite_eq_right hn,ite_eq_right e] at lt ⊢
  exact wedge g (cross_step hn) (h.right e) lt

lemma Live.high (h : W.Live x) (lt : W.second x ≤ W.first x) :
    W.Upper (W.T x).l (W.T x).p ∧
      W.Nearest (W.T x).l x.dir false (W.T x).p x.p (W.second x < W.first x) := by
  rw [show (W.T x).p = (W.rot x).p from W.cross_p _]
  have hn := h.right_hit lt
  have g : W.Gap x.l true x.p (W.rot x).p := (W.spec h.1.1 h.1.2).gap h.2.1
  by_cases e : (W.cross x).l = x.l
  · exact wedge_end g.rev (h.right hn) h.1.2 (cross_none.mp e)
  simp only [first,second,ite_eq_right hn,ite_eq_right e] at lt ⊢
  exact wedge g.rev (h.right hn) (cross_step e) lt

lemma through (s : W.Step d q a m) (s' : W.Step (!d) q c n)
    (h₁ : W.t d a < W.t d b) (h₂ : W.t d b ≤ W.t d m)
    (h₃ : W.t (!d) c < W.t (!d) b) (h₄ : W.t (!d) b < W.t (!d) n) : m = c := by
  simp only [t_not,neg_lt_neg_iff] at h₃ h₄
  have lt := h₁.trans h₃
  apply tie s.dst.1 s'.1 (mem_onLine.mp s.dst.2).2 (mem_onLine.mp s'.2.1).2 (d := d)
  have he := s.2.2.2.2.2 c s'.1 (mem_onLine.mp s'.2.1).2 lt
  refine he.eq_or_lt.resolve_right fun e => ?_
  have hh := s'.2.2.2.2.2 m s.dst.1 (mem_onLine.mp s.dst.2).2
    (by simpa using e)
  simp only [t_not,neg_le_neg_iff] at hh
  exact h₄.not_ge (h₂.trans hh)

lemma triangle (hf : Flag.At P f) (ho : W.Upper f.l f.p)
    (hx : W.Live x) (hy : W.Live y)
    (ex : W.T f = x) (ey : W.T y = f)
    (hl : W.first x ≤ W.second x) (hr : W.second y < W.first y) : W.T x = y := by
  have lx := hx.left_hit hl
  have ry := hy.right_hit hr.le
  have e : W.cross x = W.rot f := by rw [← ex,T,cross_cross]
  have ed : x.dir = f.dir := by
    have hh := cross_dir lx
    rw [e,rot_max ho] at hh
    simpa using hh.symm
  have d' : y.dir = !x.dir := by
    have hh := cross_dir (x := W.rot y) (W := W) ry
    change (W.T y).dir = _ at hh
    rw [ey,rot_dir hy.2.1] at hh
    rw [ed,hh,Bool.not_not]
  have hn := (hx.low hl).2
  have hn' := (hy.high hr.le).2
  rw [e,rot_l] at hn
  rw [ey,d'] at hn'
  have hp : (W.rot x).p = y.p := hn.uniq hn' hr hf.1
    (mem_onLine.mp (W.rotAt hf).2).2 (mem_onLine.mp hf.2).2
  have h₁ := (cross_step lx).lt
  have h₃ := (hy.right ry).lt
  rw [e,rot_l] at h₁
  rw [ey,d'] at h₃
  have hac : W.t x.dir x.l < W.t x.dir y.l :=
    h₁.trans (by simpa using h₃)
  have rx : (W.T x).l ≠ x.l := by
    intro n
    have hm : (W.rot x).p ∈ y.l := hp.symm ▸ (mem_onLine.mp hy.1.2).2
    exact hac.not_ge (no_step hx.1.1 (W.rotAt hx.1).2 (hx.no_right n) hy.1.1 hm)
  have ly : (W.cross y).l ≠ y.l := by
    intro n
    have hm : y.p ∈ x.l := hp ▸ (mem_onLine.mp (W.rotAt hx.1).2).2
    have hu := no_step hy.1.1 hy.1.2 (cross_none.mp n) hx.1.1 hm
    rw [d',t_not,t_not,neg_le_neg_iff] at hu
    exact hac.not_ge hu
  have hs := cross_step ly
  rw [d',← hp] at hs
  simp only [first,second,ite_eq_right lx,ite_eq_right ry,ite_eq_right rx,ite_eq_right ly] at hl hr
  rw [e,rot_l] at hl
  rw [ey,d'] at hr
  have h₀ := through (hx.right rx) hs h₁ hl h₃ hr
  have h₂ : (W.T x).dir = y.dir := by
    unfold T
    rw [cross_dir (x := W.rot x) (W := W) rx,rot_dir hx.2.1,d']
  have h₄ : (W.T x).p = y.p := (W.cross_p _).trans hp
  exact (show ∀ u v : Flag, u.l = v.l → u.p = v.p → u.dir = v.dir → u = v from
    by rintro ⟨a,p,d⟩ ⟨b,q,e⟩ rfl rfl rfl; rfl) _ _ h₀ h₄ h₂

end Orchard.Sweep
