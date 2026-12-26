module

public import Orchard.WSChords
public import Orchard.Torsion

/-! The real cubic chord-and-tangent law, including singular cubics.
The actual abelian group is mathlib's group of smooth Weierstrass points. -/
@[expose] public section
noncomputable section
namespace Orchard
namespace WS
open WeierstrassCurve Affine
variable {W : Curve} {F : CubicForm} {x y u v : ℝ}
  {h : W.Nonsingular x y} {k : W.Nonsingular u v}

lemma finite_tangent (ne : Point.some x y h ≠ Point.some u v k) :
    diff W (aff x y) (aff u v) = 0 ↔
    Point.some u v k = third (Point.some x y h) (Point.some x y h) := by
  rw [aff_diff h.1]
  simp only [aff,mul_one]
  by_cases hy : y = W.negY x y
  · have he := (third_zero (h := h) (k := h)).mpr ⟨rfl,hy⟩
    have hx : dx W x y ≠ 0 := by
      rw [nonsingular_iff] at h
      exact sub_ne_zero.mpr (h.2.resolve_right (not_not.mpr hy))
    have hn : u ≠ x := by
      intro e
      have hy' := (vertical ne).mp e.symm
      rw [Point.neg_some,some_eq] at hy'
      exact ne (some_eq.mpr ⟨e.symm,hy.trans hy'.2.symm⟩)
    rw [← he,dy,sub_eq_zero.mpr hy,zero_mul,add_zero]
    exact iff_of_false (mul_ne_zero hx (sub_ne_zero.mpr hn)) (Point.some_ne_zero k)
  · rw [← third_on_slope (fun e => hy e.2) ne.symm ne.symm,slope_of_Y_ne rfl hy]
    have hd : y-W.negY x y ≠ 0 := sub_ne_zero.mpr hy
    unfold dx dy
    field_simp
    constructor <;> intro he
    · linear_combination he
    · linear_combination he

lemma tangent (a b : W.Point) (ne : a ≠ b) :
    diff W (rep a) (rep b) = 0 ↔ b = third a a := by
  cases a <;> cases b
  · contradiction
  · rw [rep,rep,inf_diff,← Point.zero_def,third_neg,zero_add,neg_zero]
    simp [aff,Point.some_ne_zero]
  · rename_i x y h
    rw [rep,rep,aff_diff h.1,← Point.zero_def,third_zero]
    simp [inf,dy,sub_eq_zero]
  · exact finite_tangent ne

/-- Pull the concrete Weierstrass group back through the chosen chart. -/
def Normal.chart (D : Normal F W) : GroupChart F W.Point where
  rep a := D.M (rep a)
  points := D.points
  unique a b h := by
    obtain ⟨s,hs,e⟩ := h
    rw [← map_smul] at e
    exact rep_unique ⟨s,hs,D.M.injective e⟩
  onto _ := D.onto
  chord a b c ne ha hb := by
    simp only [← map_smul,← map_add,D.M.injective.eq_iff]
    exact chord a b c ne ha hb
  tangent a b ne := by
    change polar F (D.M (rep a)) (D.M (rep b)) = 0 ↔ _
    rw [D.derivative,mul_eq_zero,or_iff_right D.nz,tangent a b ne]

end WS

/-- The geometric group law of §2, with no external hypotheses. -/
theorem cubic_law : CubicLaw := by
  intro F hf
  obtain ⟨W,⟨D⟩⟩ := WS.normal_form hf
  exact ⟨W.Point,inferInstance,⟨D.chart⟩⟩

theorem cubic_facts : RealCubicFacts := real_cubic_facts cubic_law.with_torsion

theorem orchard_of_intermediate (s : IntermediateStructure) : OrchardFrom coarseThreshold :=
  orchard_of_inputs s cubic_law

end Orchard
