module

public import Orchard.Turn

/-! The rotation system of the wiring diagram. -/
@[expose] public section
noncomputable section
namespace Orchard.Sweep
open Finset
open scoped Classical
variable {P : Finset Point} (W : Sweep P)

def cross (x : Flag) : Flag :=
  if h : ∃ b, W.Step x.dir x.p x.l b then ⟨h.choose,x.p,!x.dir⟩ else x

variable {W} {x y : Flag} {b : Flat}

lemma cross_eq (s : W.Step x.dir x.p x.l b) : W.cross x = ⟨b,x.p,!x.dir⟩ := by
  have h : ∃ b, W.Step x.dir x.p x.l b := ⟨b,s⟩
  rw [cross,dite_eq_left h,h.choose_spec.uniq s]

lemma Step.lt {d p a} (s : W.Step d p a b) : W.t d a < W.t d b := s.2.2.2.2.1
lemma Step.dst {d p a} (s : W.Step d p a b) : b ∈ spanned P ∧ p ∈ onLine P b :=
  ⟨s.2.2.1,s.2.2.2.1⟩

lemma cross_none : (W.cross x).l = x.l ↔ ¬ ∃ b, W.Step x.dir x.p x.l b := by
  constructor
  · rintro h ⟨b,s⟩
    rw [cross_eq s] at h
    exact s.lt.ne (congrArg _ h.symm)
  intro n
  rw [cross,dite_eq_right n]

lemma cross_step (h : (W.cross x).l ≠ x.l) : W.Step x.dir x.p x.l (W.cross x).l := by
  obtain ⟨b,s⟩ := not_not.mp (mt cross_none.mpr h)
  rw [cross_eq s]
  exact s

lemma cross_dir (h : (W.cross x).l ≠ x.l) : (W.cross x).dir = !x.dir := by
  have e := cross_eq (cross_step h)
  exact congrArg Flag.dir e

@[simp] lemma cross_p (W : Sweep P) (x) : (W.cross x).p = x.p := by unfold cross; split <;> rfl
@[simp] lemma rot_l (W : Sweep P) (x) : (W.rot x).l = x.l := rfl
@[simp] lemma cross_cross (W : Sweep P) (x) : W.cross (W.cross x) = x := by
  by_cases h : ∃ b, W.Step x.dir x.p x.l b
  · obtain ⟨b,s⟩ := h
    rw [cross_eq s, cross_eq (x := ⟨b,x.p,!x.dir⟩) s.rev]
    simp
  have he : W.cross x = x := by rw [cross,dite_eq_right h]
  rw [he,he]

lemma crossAt (W : Sweep P) (hx : Flag.At P x) : Flag.At P (W.cross x) := by
  unfold cross
  split
  · rename_i h
    exact h.choose_spec.dst
  exact hx

lemma cross_inj (W : Sweep P) : Function.Injective W.cross := Function.LeftInverse.injective
  (show Function.LeftInverse W.cross W.cross from W.cross_cross)

def system (W : Sweep P) : Rotation P where
  R := W.rot
  E := W.cross
  rl := W.rot_l
  ro x := by simp [rot,Flag.o]; split <;> simp
  ra := W.rotAt
  ep := W.cross_p
  ea := W.crossAt
  ee := W.cross_cross
  r3 := W.rot3
  row := W.rotRow
  sep := by
    intro x hx h e
    have t := (cross_step (x := x.o) (W := W) (by rw [e]; exact h)).lt
    rw [e] at t
    change W.t (!x.dir) x.l < W.t (!x.dir) (W.cross x).l at t
    simp only [t_not,neg_lt_neg_iff] at t
    exact t.asymm (cross_step h).lt

def T (W : Sweep P) (x : Flag) := W.cross (W.rot x)
lemma TAt (W : Sweep P) (h : Flag.At P x) : Flag.At P (W.T x) := W.crossAt (W.rotAt h)
lemma Tinj (hx : Flag.At P x) (hy : Flag.At P y) (e : W.T x = W.T y) : x = y :=
  rotInj hx hy (W.cross_inj e)

lemma closed_iff : W.system.Closed x ↔ W.T (W.T (W.T x)) = x := by
  change W.rot (W.T (W.T x)) = W.cross x ↔ W.cross (W.rot (W.T (W.T x))) = x
  rw [← W.cross_inj.eq_iff (a := W.rot _),cross_cross]

end Orchard.Sweep
