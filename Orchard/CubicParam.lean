module

public import Orchard.Chords
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! A real affine realization of the acnodal examples, including the point
that would be at infinity in the usual cotangent parametrization. -/
@[expose] public section
noncomputable section
open Real Finset
open scoped Classical
namespace Orchard

def area (a b c : Point) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

lemma mem_iff_area {a b c : Point} (hne : a ≠ b) :
    c ∈ joinPair (a,b) ↔ area a b c = 0 := by
  change c ∈ line[ℝ,a,b] ↔ _
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [area, AffineMap.lineMap_apply_module', Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  · intro h
    unfold area at h
    by_cases he : b.1 - a.1 = 0
    · have hy : b.2 - a.2 ≠ 0 := fun e =>
        hne (Prod.ext (sub_eq_zero.mp he).symm (sub_eq_zero.mp e).symm)
      refine ⟨(c.2-a.2)/(b.2-a.2), ?_⟩
      rw [AffineMap.lineMap_apply_module']
      apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,
        Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul] <;> field_simp
      · linear_combination h
      · ring
    · refine ⟨(c.1-a.1)/(b.1-a.1), ?_⟩
      rw [AffineMap.lineMap_apply_module']
      apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,
        Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul] <;> field_simp
      · ring
      · linear_combination -h

namespace Param

def den (r x : ℝ) := sin x ^ 3 + r * cos x
def pt (r x : ℝ) : Point := (sin x / den r x, cos x / den r x)

lemma trig_det (x y z : ℝ) :
    sin x * cos y * sin z ^ 3 + sin y * cos z * sin x ^ 3 + sin z * cos x * sin y ^ 3 -
    sin x * cos z * sin y ^ 3 - sin y * cos x * sin z ^ 3 - sin z * cos y * sin x ^ 3 =
    sin (x-y) * sin (x-z) * sin (y-z) * sin (x+y+z) := by
  let u := fun a : ℝ => sin a ^ 2 + cos a ^ 2
  calc
    _ = sin x * u x * cos y * u y * sin z ^ 3 +
        sin y * u y * cos z * u z * sin x ^ 3 +
        sin z * u z * cos x * u x * sin y ^ 3 -
        sin x * u x * cos z * u z * sin y ^ 3 -
        sin y * u y * cos x * u x * sin z ^ 3 -
        sin z * u z * cos y * u y * sin x ^ 3 := by simp [u,sin_sq_add_cos_sq]
    _ = _ := by
      simp only [u,sin_sub,sin_add,cos_add]
      ring

lemma det (r x y z : ℝ) (hx : den r x ≠ 0) (hy : den r y ≠ 0) (hz : den r z ≠ 0) :
    area (pt r x) (pt r y) (pt r z) =
    sin (x-y) * sin (x-z) * sin (y-z) * sin (x+y+z) / (den r x * den r y * den r z) := by
  rw [← trig_det]
  simp only [area,pt]
  field_simp
  unfold den
  ring

lemma separate (r x y : ℝ) (hx : den r x ≠ 0) (hy : den r y ≠ 0)
    (h : pt r x = pt r y) : sin (x-y) = 0 := by
  have h₁ : sin x / den r x = sin y / den r y := congrArg Prod.fst h
  have h₂ : cos x / den r x = cos y / den r y := congrArg Prod.snd h
  rw [sin_sub]
  apply (mul_eq_zero.mp (show (sin x * cos y - cos x * sin y) * den r y = 0 by
    linear_combination cos y * (div_eq_div_iff hx hy).mp h₁ -
      sin y * (div_eq_div_iff hx hy).mp h₂)).resolve_right hy

variable {n : ℕ} [NeZero n]

def angle (a : ZMod n) : ℝ := a.val * π / n

lemma mod_pi (i : ℤ) : sin (i * π / (n : ℝ)) = 0 ↔ (i : ZMod n) = 0 := by
  rw [sin_eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k, ?_⟩
    have he : (i : ℝ) = n * (k : ℝ) := by
      apply mul_right_cancel₀ pi_ne_zero
      linear_combination - (eq_div_iff hn).mp h
    exact_mod_cast he
  · rintro ⟨k,rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    field_simp

lemma angle_ne {a b : ZMod n} (h : a ≠ b) : sin (angle a - angle b) ≠ 0 := by
  have he : angle a - angle b = ((↑a.val - ↑b.val : ℤ) : ℝ) * π / n := by
    simp only [angle, Int.cast_sub, Int.cast_natCast]
    ring
  rw [he, ne_eq, mod_pi]
  simpa only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero] using h

lemma angle_sum (a b c : ZMod n) :
    sin (angle a + angle b + angle c) = 0 ↔ c = third a b := by
  have he : angle a + angle b + angle c = ((↑a.val + ↑b.val + ↑c.val : ℤ) : ℝ) * π / n := by
    simp only [angle, Int.cast_add, Int.cast_natCast]
    ring
  rw [he,mod_pi]
  simp only [Int.cast_add, Int.cast_natCast,ZMod.natCast_zmod_val]
  constructor
  · intro h
    calc
      c = third a b + (a+b+c) := by unfold third; abel
      _ = _ := by rw [h, add_zero]
  · rintro rfl
    unfold third
    abel

lemma chart (n : ℕ) [NeZero n] : ∃ r, ∀ i : ZMod n, den r (angle i) ≠ 0 := by
  let bad := (univ : Finset (ZMod n)).image fun i => -(sin (angle i)^3) / cos (angle i)
  obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset bad
  refine ⟨r, fun i he => ?_⟩
  unfold den at he
  by_cases hc : cos (angle i) = 0
  · have hs : sin (angle i) = 0 := by simpa [hc] using he
    have h := sin_sq_add_cos_sq (angle i)
    simp [hs,hc] at h
  exact hr (mem_image.mpr ⟨i,mem_univ _,(div_eq_iff hc).mpr (by linarith)⟩)

end Param
end Orchard
