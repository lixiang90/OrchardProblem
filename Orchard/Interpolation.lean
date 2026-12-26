module

public import Orchard.Frame
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Homogeneous cubic interpolation on finite sets of real points. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical

abbrev Lin := Hom →ₗ[ℝ] ℝ
abbrev Quad := Hom →ₗ[ℝ] Lin
abbrev Tri := Hom →ₗ[ℝ] Quad

namespace Interp

abbrev Coeff := Fin 10 → ℝ

def x : Lin := LinearMap.fst _ _ _
def y : Lin := (LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)
def z : Lin := (LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _)

def e₁ : Hom := (1,0,0)
def e₂ : Hom := (0,1,0)
def e₃ : Hom := (0,0,1)

def V (p : Hom) : Coeff →ₗ[ℝ] ℝ where
  toFun a := a 0*p.1^3+a 1*p.2.1^3+a 2*p.2.2^3+
    a 3*p.1^2*p.2.1+a 4*p.2.1^2*p.1+a 5*p.1^2*p.2.2+
    a 6*p.2.2^2*p.1+a 7*p.2.1^2*p.2.2+a 8*p.2.2^2*p.2.1+a 9*p.1*p.2.1*p.2.2
  map_add' a b := by simp; ring
  map_smul' t a := by simp; ring

def cross (T : Tri) (u v : Hom) := T u u v+T u v u+T v u u

def code (T : Tri) : Coeff :=
  ![T e₁ e₁ e₁,T e₂ e₂ e₂,T e₃ e₃ e₃,
    cross T e₁ e₂,cross T e₂ e₁,cross T e₁ e₃,cross T e₃ e₁,
    cross T e₂ e₃,cross T e₃ e₂,
    T e₁ e₂ e₃ + T e₁ e₃ e₂ + T e₂ e₁ e₃ + T e₂ e₃ e₁ + T e₃ e₁ e₂ + T e₃ e₂ e₁]

lemma V_code (T : Tri) (p : Hom) : V p (code T) = T p p p := by
  have he : p = p.1 • e₁+p.2.1 • e₂+p.2.2 • e₃ := by ext <;> simp [e₁,e₂,e₃]
  conv => rhs; rw [he]
  simp only [V,LinearMap.coe_mk,AddHom.coe_mk,code,cross,Matrix.cons_val,
    map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

set_option maxHeartbeats 800000 in
lemma V_inj (a b : Coeff) (h : ∀ p, V p a = V p b) : a = b := by
  have h₀ := h (1,0,0)
  have h₁ := h (0,1,0)
  have h₂ := h (0,0,1)
  have h₃ := h (1,1,0)
  have h₄ := h (1,-1,0)
  have h₅ := h (1,0,1)
  have h₆ := h (1,0,-1)
  have h₇ := h (0,1,1)
  have h₈ := h (0,1,-1)
  have h₉ := h (1,1,1)
  norm_num [V] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  funext i
  fin_cases i <;> norm_num <;> linarith

def product (l m n : Lin) : Tri := l.smulRight (m.smulRight n)

@[simp] lemma product_apply (l m n : Lin) (v : Hom) :
    product l m n v v v = l v * (m v * n v) := by simp [product]

def polynomial (a : Coeff) : Tri :=
  a 0 • product x x x + a 1 • product y y y + a 2 • product z z z +
  a 3 • product x x y + a 4 • product y y x + a 5 • product x x z +
  a 6 • product z z x + a 7 • product y y z + a 8 • product z z y + a 9 • product x y z

lemma polynomial_apply (a : Coeff) (p : Hom) : polynomial a p p p = V p a := by
  simp [polynomial,V,x,y,z]
  ring

def restrict (S : Finset Point) : Coeff →ₗ[ℝ] (↥S → ℝ) where
  toFun a p := V (liftPt p) a
  map_add' a b := by ext; simp
  map_smul' t a := by ext; simp

/-- Any nine points (or fewer) lie on a nonzero real cubic. -/
lemma nine {S : Finset Point} (hc : S.card ≤ 9) :
    ∃ F : CubicForm, ∀ p ∈ S, F.eval (liftPt p) = 0 := by
  have hh : ¬Function.Injective (restrict S) := by
    intro hi
    have := LinearMap.finrank_le_finrank_of_injective hi
    simp [Coeff] at this
    omega
  rw [injective_iff_map_eq_zero] at hh
  push Not at hh
  obtain ⟨a,ha,hn⟩ := hh
  have h : ∃ p, polynomial a p p p ≠ 0 := by
    by_contra! he
    apply hn
    apply V_inj
    intro p
    rw [← polynomial_apply,he,map_zero]
  exact ⟨⟨polynomial a,h⟩,fun p hp => (polynomial_apply a (liftPt p)).trans
    (congrFun ha ⟨p,hp⟩)⟩

def line (a b : Point) : Lin :=
  (b.1-a.1) • (y-a.2 • z) - (b.2-a.2) • (x-a.1 • z)

lemma line_zero {a b p : Point} (ne : a ≠ b) :
    line a b (liftPt p) = 0 ↔ p ∈ joinPair (a,b) := by
  rw [mem_iff_area ne]
  simp [line,x,y,z,liftPt,area]

end Interp
end Orchard
