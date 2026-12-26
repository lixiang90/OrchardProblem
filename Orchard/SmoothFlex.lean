module

public import Orchard.Odd

/-! Finding a real flex on a nonsingular cubic without a normal form.
The quadratic polar on the tangent plane factors through its one-dimensional
quotient by the contact point. A sum of three of its values is an odd test. -/
@[expose] public section
noncomputable section
namespace Orchard
open PencilPoly

def unitX : Hom := (1,0,0)
def unitY : Hom := (0,1,0)
def unitZ : Hom := (0,0,1)

lemma eval_cont (F : CubicForm) : Continuous F.eval := by
  have h : ∀ p : Hom, Frame unitX unitY unitZ (p.1,p.2.1,p.2.2) = p := by
    intro p
    ext <;> simp [frame_apply,unitX,unitY,unitZ]
  conv => arg 1; change (fun p => F.eval p); ext p; rw [← h p,frame_eval]
  fun_prop

lemma polar_cont (F : CubicForm) {u v : Hom → Hom} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun p => polar F (u p) (v p)) := by
  simp_rw [eval_polar]
  exact (((((eval_cont F).comp (hu.add hv)).sub ((eval_cont F).comp (hu.sub hv))).sub
    (continuous_const.mul ((eval_cont F).comp hv)))).div_const _

def skew (F : CubicForm) (a b u : Hom) :=
  polar F u a • b - polar F u b • a

def testFlex (F : CubicForm) (u : Hom) :=
  polar F (skew F unitX unitY u) u +
  polar F (skew F unitY unitZ u) u +
  polar F (skew F unitZ unitX u) u

variable {F : CubicForm} {u x z : Hom}

lemma skew_tan (F : CubicForm) (a b u : Hom) : polar F u (skew F a b u) = 0 := by
  rw [skew,sub_eq_add_neg,← neg_smul,polar_target]
  ring

lemma test_cont (F : CubicForm) : Continuous (testFlex F) := by
  have h (a b : Hom) : Continuous (fun p => polar F (skew F a b p) p) := by
    exact polar_cont F (((polar_cont F continuous_id continuous_const).smul continuous_const).sub
      ((polar_cont F continuous_id continuous_const).smul continuous_const)) continuous_id
  exact ((h _ _).add (h _ _)).add (h _ _)

lemma test_odd (F : CubicForm) (u : Hom) : testFlex F (-u) = -testFlex F u := by
  have h (a b : Hom) : skew F a b (-u) = skew F a b u := by
    simp [skew,polar]
  simp only [testFlex,h,polar,map_neg,LinearMap.neg_apply]
  ring

lemma tangent_frame (hf : F.eval u = 0) (hu : u ≠ 0) (hx : ∀ t : ℝ, x ≠ t • u)
    (ht : polar F u x = 0) (hz : polar F u z ≠ 0) :
    Function.Bijective (Frame u x z) := by
  apply independent_three u x z hu hx
  intro h
  exact hz (polar_line hf ht h)

lemma quadratic_tan (hf : F.eval u = 0) (hu : u ≠ 0) (hx : ∀ t : ℝ, x ≠ t • u)
    (ht : polar F u x = 0) (hz : polar F u z ≠ 0)
    {v : Hom} (hv : polar F u v = 0) :
    ∃ b : ℝ, polar F v u = b^2 * polar F x u := by
  obtain ⟨⟨a,b,c⟩,rfl⟩ := (tangent_frame hf hu hx ht hz).2 v
  have he : polar F u (a • u + b • x) = 0 :=
    polar_line hf ht ⟨a,b,rfl⟩
  rw [frame_apply,← one_smul ℝ (a • u + b • x),polar_target,he,mul_zero,zero_add] at hv
  have hc : c = 0 := (mul_eq_zero.mp hv).resolve_right hz
  have hm : mixed F u x u = 2*polar F u x := by unfold mixed polar; ring
  refine ⟨b,?_⟩
  rw [hc,frame_apply,zero_smul,add_zero,polar_split,hm,ht,polar_self,hf]
  ring

lemma skew_independent (hz : polar F u z ≠ 0) :
    (∀ t : ℝ, skew F unitX unitY u ≠ t • u) ∨
    (∀ t : ℝ, skew F unitY unitZ u ≠ t • u) ∨
    (∀ t : ℝ, skew F unitZ unitX u ≠ t • u) := by
  by_contra! he
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩,⟨t,ht⟩⟩ := he
  have h (a b : Hom) (i j : ℝ) (ha : a = i • u) (hb : b = j • u) :
      a.1*b.2.1=a.2.1*b.1 ∧ a.2.1*b.2.2=a.2.2*b.2.1 ∧ a.2.2*b.1=a.1*b.2.2 := by
    rw [ha,hb]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    exact ⟨by ring,by ring,by ring⟩
  have h₁ := (h _ _ _ _ hr ht).2.1
  have h₂ := (h _ _ _ _ hr hs).2.2
  have h₃ := (h _ _ _ _ hs ht).1
  simp [skew,unitX,unitY,unitZ] at h₁ h₂ h₃
  have he : z = (1:ℝ) • (z.1 • unitX + z.2.1 • unitY) + z.2.2 • unitZ := by
    ext <;> simp [unitX,unitY,unitZ]
  apply hz
  rw [he,polar_target,polar_target]
  simp [unitX,unitY,unitZ,h₁,h₂,h₃]

lemma smooth_flex (hF : F.irred) (hr : ∀ u : Hom, u ≠ 0 → F.eval u = 0 →
    ∃ z, polar F u z ≠ 0) : HasFlex F := by
  have hodd : ∀ u, F.eval (-u) = -F.eval u := by
    intro v
    simpa [show (-1:ℝ)^3 = -1 by norm_num] using eval_smul F v (-1)
  obtain ⟨u,hu,hf,he⟩ := common_odd _ _ (eval_cont F) (test_cont F) hodd (test_odd F)
  obtain ⟨z,hz⟩ := hr u hu hf
  let a := skew F unitX unitY u
  let b := skew F unitY unitZ u
  let c := skew F unitZ unitX u
  have ha : polar F u a = 0 := skew_tan _ _ _ _
  have hb : polar F u b = 0 := skew_tan _ _ _ _
  have hc : polar F u c = 0 := skew_tan _ _ _ _
  change polar F a u + polar F b u + polar F c u = 0 at he
  have step (x y w : Hom) (hx : ∀ t : ℝ, x ≠ t • u) (ht : polar F u x = 0)
      (hy : polar F u y = 0) (hw : polar F u w = 0)
      (eq : polar F x u + polar F y u + polar F w u = 0) : HasFlex F := by
    obtain ⟨s,hs⟩ := quadratic_tan hf hu hx ht hz hy
    obtain ⟨t,ht'⟩ := quadratic_tan hf hu hx ht hz hw
    rw [hs,ht'] at eq
    have e : (1+s^2+t^2)*polar F x u = 0 := by linear_combination eq
    exact flex_of_independent hF hu hf hz ht
      ((mul_eq_zero.mp e).resolve_left (by positivity)) hx
  rcases skew_independent hz with h|h|h
  · exact step a b c h ha hb hc he
  · exact step b a c h hb ha hc (by linarith only [he])
  · exact step c a b h hc ha hb (by linarith only [he])

end Orchard
