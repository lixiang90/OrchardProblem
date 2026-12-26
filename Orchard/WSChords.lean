module

public import Orchard.WSPoints

/-! Chords in the Weierstrass chart. The factorisation in mathlib applies
also when the first two roots coincide, so it also handles tangents. -/
@[expose] public section
noncomputable section
namespace Orchard.WS
open WeierstrassCurve Affine
variable {W : Curve} {x y u v z w : ℝ}
  {h : W.Nonsingular x y} {k : W.Nonsingular u v} {l : W.Nonsingular z w}

open Polynomial in
lemma root_on_line (h : W.Equation z w) {m : ℝ} (he : w = m*(z-x)+y) :
    (W.addPolynomial x y m).eval z = 0 := by
  subst w
  rw [Equation] at h
  rw [addPolynomial,linePolynomial,polynomial]
  rw [polynomial] at h
  simp only [eval_C,eval_X,eval_add,eval_sub,eval_mul,eval_pow,
    Polynomial.evalEval] at h ⊢
  exact h

lemma third_on_slope (ne : ¬ (x = u ∧ y = W.negY u v))
    (n₁ : Point.some z w l ≠ Point.some x y h)
    (n₂ : Point.some z w l ≠ Point.some u v k) :
    w = W.slope x u y v * (z-x)+y ↔
    Point.some z w l = third (Point.some x y h) (Point.some u v k) := by
  let m := W.slope x u y v
  have hm : v = m*(u-x)+y := by
    unfold m
    by_cases hx : x = u
    · have hy := Y_eq_of_Y_ne h.1 k.1 hx (fun e => ne ⟨hx,e⟩)
      rw [hx,sub_self,mul_zero,zero_add,hy]
    rw [slope_of_X_ne hx]
    field_simp
    ring
  rw [third_neg,Point.add_some ne,Point.neg_some,some_eq]
  simp only [addY,negY_negY,negAddY]
  constructor
  · intro hw
    have hr := root_on_line l.1 hw
    rw [addPolynomial_slope h.1 k.1 ne] at hr
    simp only [Polynomial.eval_neg,Polynomial.eval_mul,Polynomial.eval_sub,
      Polynomial.eval_C,Polynomial.eval_X,neg_eq_zero,mul_eq_zero,sub_eq_zero] at hr
    have he := hr.resolve_left (by
      rintro (e|e)
      · exact n₁ (some_eq.mpr ⟨e,by rw [hw,e,sub_self,mul_zero,zero_add]⟩)
      · exact n₂ (some_eq.mpr ⟨e,by rw [hw,e]; exact hm.symm⟩))
    exact ⟨he,by rw [hw,he]⟩
  · rintro ⟨he,he'⟩
    rw [he,he']

lemma slope_iff (hx : x ≠ u) :
    spans (aff x y) (aff u v) (aff z w) ↔ w = W.slope x u y v*(z-x)+y := by
  rw [slope_of_X_ne hx]
  have hxu := sub_ne_zero.mpr hx
  constructor
  · rintro ⟨s,t,he⟩
    simp [aff] at he
    obtain ⟨rfl,rfl,he⟩ := he
    have hs : s = 1-t := by linarith
    rw [hs]
    field_simp
    ring
  · intro he
    refine ⟨(z-u)/(x-u),(x-z)/(x-u),?_⟩
    rw [he]
    ext <;> simp [aff] <;> field_simp <;> ring

lemma finite_chord (ne : Point.some x y h ≠ Point.some u v k)
    (n₁ : Point.some z w l ≠ Point.some x y h)
    (n₂ : Point.some z w l ≠ Point.some u v k) :
    spans (aff x y) (aff u v) (aff z w) ↔
      Point.some z w l = third (Point.some x y h) (Point.some u v k) := by
  by_cases hx : x = u
  · have hy := (Y_eq_of_X_eq h.1 k.1 hx).resolve_left
      (fun e => ne (some_eq.mpr ⟨hx,e⟩))
    have he := (third_zero (h := h) (k := k)).mpr ⟨hx,hy⟩
    rw [← he]
    refine iff_of_false ?_ (Point.some_ne_zero l)
    rintro ⟨s,t,hs⟩
    simp [aff] at hs
    have e : z = u := by rw [hs.1,hx,← add_mul,← hs.2.2,one_mul]
    rcases Y_eq_of_X_eq l.1 k.1 e with h'|h'
    · exact n₂ (some_eq.mpr ⟨e,h'⟩)
    exact n₁ (some_eq.mpr ⟨e.trans hx.symm,h'.trans hy.symm⟩)
  exact (slope_iff hx).trans (third_on_slope (fun h => hx h.1) n₁ n₂)

lemma span_inf : spans inf (aff x y) (aff u v) ↔ x = u := by
  constructor
  · rintro ⟨a,b,h⟩
    simp [inf,aff] at h
    rw [h.1,← h.2.2,one_mul]
  · intro he
    exact ⟨v-y,1,by ext <;> simp [inf,aff,he]⟩

lemma span_swap {a b c : Hom} : spans a b c ↔ spans b a c :=
  ⟨fun ⟨s,t,h⟩ => ⟨t,s,h.trans (add_comm _ _)⟩,fun ⟨s,t,h⟩ => ⟨t,s,h.trans (add_comm _ _)⟩⟩

lemma span_last_inf (ne : Point.some x y h ≠ Point.some u v k) :
    spans (aff x y) (aff u v) inf ↔ x = u := by
  constructor
  · rintro ⟨a,b,he⟩
    simp [aff,inf] at he
    have hb : b = -a := by linarith [he.2.2]
    have hn : a ≠ 0 := by
      intro e
      have := he.2.1
      simp [hb,e] at this
    apply mul_left_cancel₀ hn
    rw [hb] at he
    linarith [he.1]
  · intro he
    have hy : y ≠ v := fun e => ne (some_eq.mpr ⟨he,e⟩)
    refine ⟨(y-v)⁻¹,-(y-v)⁻¹,?_⟩
    ext <;> simp [aff,inf,he]
    field_simp
    ring

lemma chord (a b c : W.Point) (ne : a ≠ b) (n₁ : c ≠ a) (n₂ : c ≠ b) :
    spans (rep a) (rep b) (rep c) ↔ c = third a b := by
  cases a <;> cases b <;> cases c <;> try contradiction
  · rw [rep,rep,rep,span_inf,vertical n₂.symm,← Point.zero_def,third_neg,zero_add]
  · rw [rep,rep,rep,span_swap,span_inf,vertical n₁.symm,← Point.zero_def,third_neg,add_zero]
  · rw [rep,rep,rep,span_last_inf ne,vertical ne]
    rw [← Point.zero_def,third_neg,eq_comm (a := (0 : W.Point)),neg_eq_zero,
      add_eq_zero_iff_neg_eq,eq_comm]
  · exact finite_chord ne n₁ n₂

end Orchard.WS
