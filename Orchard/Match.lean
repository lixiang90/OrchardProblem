module

public import Orchard.Crossing

/-! The two strict first hits at the same outer sector close a triangle.
Ties are counted twice in the later estimate, never broken arbitrarily. -/
@[expose] public section
noncomputable section
namespace Orchard.Sweep
open Finset
open scoped Classical
variable {P : Finset Point} (W : Sweep P)

def Live (x : Flag) : Prop :=
  Flag.At P x ∧ ¬ W.Upper x.l x.p ∧ (W.cross x).l ≠ x.l ∧ (W.T x).l ≠ x.l
def first (x : Flag) := W.t x.dir (W.cross x).l
def second (x : Flag) := W.t x.dir (W.T x).l

variable {W} {x y f : Flag} {a b c m n : Flat} {q : Point} {d : Bool}

lemma rot_dir {x : Flag} (n : ¬ W.Upper x.l x.p) : (W.rot x).dir = x.dir :=
  ite_eq_right n
lemma rot_max {x : Flag} (h : W.Upper x.l x.p) : (W.rot x).dir = !x.dir :=
  ite_eq_left h

lemma Live.left (h : W.Live x) : W.Step x.dir x.p x.l (W.cross x).l := cross_step h.2.2.1
lemma Live.right (h : W.Live x) : W.Step x.dir (W.rot x).p x.l (W.T x).l := by
  have hs := cross_step (show (W.cross (W.rot x)).l ≠ (W.rot x).l from h.2.2.2)
  rw [rot_dir h.2.1] at hs
  exact hs

lemma Live.low (h : W.Live x) (lt : W.first x ≤ W.second x) :
    W.Lower (W.cross x).l (W.cross x).p ∧ (W.first x < W.second x →
      W.Nearest (W.cross x).l x.dir true (W.cross x).p (W.rot x).p) := by
  rw [cross_p]
  exact wedge ((W.spec h.1.1 h.1.2).gap h.2.1) h.left h.right lt

lemma Live.high (h : W.Live x) (lt : W.second x ≤ W.first x) :
    W.Upper (W.T x).l (W.T x).p ∧ (W.second x < W.first x →
      W.Nearest (W.T x).l x.dir false (W.T x).p x.p) := by
  rw [show (W.T x).p = (W.rot x).p from W.cross_p _]
  exact wedge ((W.spec h.1.1 h.1.2).gap h.2.1).rev h.right h.left lt

lemma through (s : W.Step d q a m) (s' : W.Step (!d) q c n)
    (h₁ : W.t d a < W.t d b) (h₂ : W.t d b < W.t d m)
    (h₃ : W.t (!d) c < W.t (!d) b) (h₄ : W.t (!d) b < W.t (!d) n) : m = c := by
  simp only [t_not,neg_lt_neg_iff] at h₃ h₄
  have lt := h₁.trans h₃
  apply tie s.dst.1 s'.1 (mem_onLine.mp s.dst.2).2 (mem_onLine.mp s'.2.1).2 (d := d)
  have he := s.2.2.2.2.2 c s'.1 (mem_onLine.mp s'.2.1).2 lt
  refine he.eq_or_lt.resolve_right fun e => ?_
  have hh := s'.2.2.2.2.2 m s.dst.1 (mem_onLine.mp s.dst.2).2
    (by simpa using e)
  simp only [t_not,neg_le_neg_iff] at hh
  exact (h₂.trans_le hh).asymm h₄

lemma triangle (hf : Flag.At P f) (ho : W.Upper f.l f.p)
    (hx : W.Live x) (hy : W.Live y)
    (ex : W.T f = x) (ey : W.T y = f)
    (hl : W.first x < W.second x) (hr : W.second y < W.first y) : W.T x = y := by
  have e : W.cross x = W.rot f := by rw [← ex,T,cross_cross]
  have ed : x.dir = f.dir := by
    have hh := cross_dir hx.2.2.1
    rw [e,rot_max ho] at hh
    simpa using hh.symm
  have d' : y.dir = !x.dir := by
    have hh := cross_dir (x := W.rot y) (W := W) hy.2.2.2
    change (W.T y).dir = _ at hh
    rw [ey,rot_dir hy.2.1] at hh
    rw [ed,hh,Bool.not_not]
  have hn := (hx.low hl.le).2 hl
  have hn' := (hy.high hr.le).2 hr
  rw [e,rot_l] at hn
  rw [ey,d'] at hn'
  have hp : (W.rot x).p = y.p := hn.uniq hn' hf.1
    (mem_onLine.mp (W.rotAt hf).2).2 (mem_onLine.mp hf.2).2
  have hs := hy.left
  rw [d',← hp] at hs
  have h₁ := hx.left.lt
  have h₃ := hy.right.lt
  unfold first second at hl hr
  rw [e,rot_l] at h₁ hl
  rw [ey,d'] at h₃ hr
  have h₀ := through hx.right hs h₁ hl h₃ hr
  have h₂ : (W.T x).dir = y.dir := by
    unfold T
    rw [cross_dir (x := W.rot x) (W := W) hx.2.2.2,rot_dir hx.2.1,d']
  have h₄ : (W.T x).p = y.p := (W.cross_p _).trans hp
  exact (show ∀ u v : Flag, u.l = v.l → u.p = v.p → u.dir = v.dir → u = v from
    by rintro ⟨a,p,d⟩ ⟨b,q,e⟩ rfl rfl rfl; rfl) _ _ h₀ h₄ h₂

end Orchard.Sweep
