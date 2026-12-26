module

public import Orchard.Normal

/-! Affine representatives of all smooth points, with a single point at
infinity. The coordinates are transported by an invertible linear map. -/
@[expose] public section
noncomputable section
namespace Orchard.WS
open WeierstrassCurve Affine
variable {F : CubicForm} {W : Curve}

def rep : W.Point → Hom
  | .zero => inf
  | .some x y _ => aff x y

@[simp] lemma rep_zero : rep (0 : W.Point) = inf := rfl
@[simp] lemma rep_some {x y : ℝ} (h : W.Nonsingular x y) :
    rep (.some x y h) = aff x y := rfl

lemma rep_points (a : W.Point) :
    rep a ≠ 0 ∧ equation W (rep a) = 0 ∧ ∃ v, diff W (rep a) v ≠ 0 := by
  cases a with
  | zero => exact ⟨by simp [rep,inf],by simp [rep,inf,equation],(0,0,1),by simp [rep,inf_diff]⟩
  | some x y h => exact ⟨by simp [aff],aff_eq.mpr h.1,(nonsing_iff h.1).mp h⟩

lemma rep_unique {a b : W.Point} (h : samePoint (rep a) (rep b)) : a = b := by
  obtain ⟨t,ht,he⟩ := h
  cases a <;> cases b <;> simp [rep,inf,aff,Ne.symm ht] at he ⊢
  obtain ⟨ha,hb,hc⟩ := he
  simp [← hc] at ha hb
  exact ⟨ha,hb⟩

lemma Normal.points (D : Normal F W) (a : W.Point) :
    D.M (rep a) ≠ 0 ∧ F.eval (D.M (rep a)) = 0 ∧ ∃ v, polar F (D.M (rep a)) v ≠ 0 := by
  obtain ⟨hn,hf,v,hv⟩ := rep_points a
  exact ⟨by simpa using hn, by rw [D.eq,hf,mul_zero],
    D.M v, by rw [D.derivative]; exact mul_ne_zero D.nz hv⟩

lemma Normal.onto (D : Normal F W) {u : Hom} (hu : u ≠ 0)
    (he : F.eval u = 0) (hs : ∃ v, polar F u v ≠ 0) :
    ∃ a : W.Point, samePoint u (D.M (rep a)) := by
  obtain ⟨⟨x,y,z⟩,rfl⟩ := D.M.surjective u
  by_cases hz : z = 0
  · subst z
    rw [D.eq] at he
    have hx : x = 0 := by simpa [equation] using (mul_eq_zero.mp he).resolve_left D.nz
    subst x
    have hy : y ≠ 0 := by
      intro h
      subst y
      exact hu (map_zero D.M)
    refine ⟨0,y,hy,?_⟩
    rw [← map_smul]
    simp [inf]
  let a := x/z
  let b := y/z
  have heq : D.M (x,y,z) = z • D.M (aff a b) := by
    rw [← map_smul]
    simp [aff,a,b]
    constructor <;> field_simp
  rw [heq,eval_smul,D.eq] at he
  have hab : W.Equation a b := aff_eq.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp he).resolve_left (pow_ne_zero 3 hz))).resolve_left D.nz)
  have h : W.Nonsingular a b := by
    obtain ⟨v,hv⟩ := hs
    obtain ⟨t,rfl⟩ := D.M.surjective v
    rw [heq,← one_smul ℝ (D.M t),polar_scale,D.derivative] at hv
    apply (nonsing_iff hab).mpr
    exact ⟨t,fun ht => hv (by rw [ht,mul_zero,mul_zero])⟩
  exact ⟨.some a b h,z,hz,heq⟩

lemma some_eq {x y u v : ℝ} {h : W.Nonsingular x y} {k : W.Nonsingular u v} :
    (Point.some x y h = Point.some u v k) ↔ x = u ∧ y = v := by simp

lemma third_neg (a b : W.Point) : third a b = -(a+b) := by unfold third; abel

lemma vertical {x y u v : ℝ} {h : W.Nonsingular x y} {k : W.Nonsingular u v}
    (ne : Point.some x y h ≠ Point.some u v k) :
    x = u ↔ Point.some u v k = -Point.some x y h := by
  rw [Point.neg_some,some_eq]
  exact ⟨fun eq => ⟨eq.symm,(Y_eq_of_X_eq k.1 h.1 eq.symm).resolve_left
    (fun e => ne (some_eq.mpr ⟨eq,e.symm⟩))⟩,fun e => e.1.symm⟩

/-- A vertical line or a vertical tangent gives zero sum. -/
lemma third_zero {x y u v : ℝ} {h : W.Nonsingular x y} {k : W.Nonsingular u v} :
    (0 : W.Point) = third (.some x y h) (.some u v k) ↔ x = u ∧ y = W.negY u v := by
  rw [third_neg,eq_comm,neg_eq_zero,add_eq_zero_iff_eq_neg,Point.neg_some,some_eq]

end Orchard.WS
