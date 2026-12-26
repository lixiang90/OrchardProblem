module

public import Orchard.Polar
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.ComputeDegree

/-! Discriminants of pencil sections of a cubic. No plane Bézout theorem is
needed. A contact of multiplicity exactly two certifies nonvanishing. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical
namespace Orchard.PencilPoly

variable {F : CubicForm} {p u v w : Hom}

def disc {R : Type} [CommRing R] (a b c d : R) :=
  b^2*c^2 - 4*a*c^3 - 4*b^3*d - 27*a^2*d^2 + 18*a*b*c*d

def mixed (F : CubicForm) (x y z : Hom) :=
  F.tri x y z + F.tri x z y + F.tri y x z + F.tri y z x + F.tri z x y + F.tri z y x

lemma polar_split (F : CubicForm) (x y z : Hom) (s t : ℝ) :
    polar F (s • x + t • y) z =
      s^2*polar F x z + s*t*mixed F x y z + t^2*polar F y z := by
  simp only [polar,mixed,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

lemma polar_target (F : CubicForm) (x y z : Hom) (s t : ℝ) :
    polar F z (s • x + t • y) = s * polar F z x + t * polar F z y := by
  simp only [polar,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

lemma disc_at_tangent (hu : F.eval u = 0) (hc : polar F u p = 0)
    (h : spans u p v) :
    disc (F.eval p) (polar F p v) (polar F v p) (F.eval v) = 0 := by
  obtain ⟨s,t,rfl⟩ := h
  have he : mixed F u p p = 2*polar F p u := by unfold mixed polar; ring
  have hp : polar F p p = 3 * F.eval p := by unfold polar CubicForm.eval; ring
  rw [polar_target,polar_split,expand_cubic,hu,hc,he,hp]
  unfold disc
  ring

def b (F : CubicForm) (p u w : Hom) : ℝ[X] :=
  C (polar F p u) + X * C (polar F p w)
def c (F : CubicForm) (p u w : Hom) : ℝ[X] :=
  C (mixed F u w p) + X * C (polar F w p)
def d (F : CubicForm) (u w : Hom) : ℝ[X] :=
  C (polar F u w) + X * C (polar F w u) + X^2 * C (F.eval w)

def equation (F : CubicForm) (p u w : Hom) : ℝ[X] :=
  disc (C (F.eval p)) (b F p u w) (X*c F p u w) (X*d F u w)

set_option maxHeartbeats 800000 in
lemma degree_bound (F : CubicForm) (p u w : Hom) :
    (equation F p u w).natDegree ≤ 6 := by
  unfold equation disc b c d
  compute_degree

private lemma factor (a b c d : ℝ[X]) :
    disc a b (X*c) (X*d) = X * (b^2*X*c^2 - 4*a*X^2*c^3 - 4*b^3*d -
      27*a^2*X*d^2 + 18*a*b*X*c*d) := by
  unfold disc
  ring

lemma equation_ne (hb : polar F p u ≠ 0) (hd : polar F u w ≠ 0) :
    equation F p u w ≠ 0 := by
  rw [equation,factor]
  apply mul_ne_zero X_ne_zero
  intro h
  have h0 := congrArg (eval (0 : ℝ)) h
  simp [b,c,d,hb,hd] at h0

lemma equation_zero (hu : F.eval u = 0) (hc : polar F u p = 0)
    (hv : F.eval v = 0) (hv' : polar F v p = 0)
    {s : ℝ} (hs : spans v p (u + s • w)) :
    (equation F p u w).eval s = 0 := by
  have ha : (b F p u w).eval s = polar F p (u + s • w) := by
    have he := polar_target F u w p 1 s
    simp [b] at he ⊢
    rw [he, mul_comm s]
  have h₁ : (X*c F p u w).eval s = polar F (u + s • w) p := by
    have he := polar_split F u w p 1 s
    simp [c,hc] at he ⊢
    rw [he]
    ring
  have h₂ : (X*d F u w).eval s = F.eval (u + s • w) := by
    have he := expand_cubic F u w 1 s
    simp [d,hu] at he ⊢
    rw [he]
    ring
  have hdis := disc_at_tangent hv hv' hs
  rw [equation]
  generalize hx : X*c F p u w = c' at *
  generalize hy : X*d F u w = d' at *
  simp only [disc,eval_add,eval_mul,eval_sub,eval_pow,eval_C,eval_ofNat,ha,h₁,h₂]
  exact hdis

end Orchard.PencilPoly
