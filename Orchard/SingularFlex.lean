module

public import Orchard.SmoothFlex

/-! A singular irreducible cubic admits the normalisation
(x² + k y²) z + c x y² + d y³. Its smooth flexes can be found by a
binary cubic, including the case of a double tangent at the singularity. -/
@[expose] public section
noncomputable section
namespace Orchard
open PencilPoly

variable {F : CubicForm} {o : Hom}

lemma has_second (hF : F.irred) (ho : o ≠ 0) (hf : F.eval o = 0)
    (hs : ∀ v, polar F o v = 0) : ∃ x, polar F x o ≠ 0 := by
  by_contra! no
  obtain ⟨u,hu⟩ := outside_pair o o
  have hn : ∀ t : ℝ, u ≠ t • o := fun t e => hu ⟨t,0,by simpa using e⟩
  obtain ⟨v,hv⟩ := outside_pair o u
  have h := (independent_three _ _ _ ho hn hv).1
  let f := fun p : ℝ × ℝ => F.eval (p.1 • u + p.2 • v)
  have hc : Continuous f := (eval_cont _).comp (by fun_prop :
    Continuous (fun p : ℝ × ℝ => p.1 • u + p.2 • v))
  have hh : ∀ p : ℝ × ℝ, p.1^2+p.2^2=1 → f (-p) = -f p := by
    intro p _
    simp only [f,Prod.fst_neg,Prod.snd_neg,neg_smul,← neg_add]
    simp [CubicForm.eval]
    ring
  obtain ⟨⟨a,b⟩,he,he'⟩ := odd_circle f hc hh
  have hne : ∀ t : ℝ, a • u + b • v ≠ t • o := by
    intro t e
    have eq := h (show Frame o u v (0,a,b) = Frame o u v (t,0,0) by simp [frame_apply,e])
    simp at eq
    simp [eq.2.1,eq.2.2] at he
  obtain ⟨s,t,he''⟩ := hF o _ ho hne
  apply he''
  change F.eval (a • u + b • v) = 0 at he'
  rw [expand_cubic,hf,hs,no,he']
  ring

def singularForm (k c d : ℝ) (p : Hom) : ℝ :=
  (p.1^2 + k*p.2.1^2)*p.2.2 + c*p.1*p.2.1^2 + d*p.2.1^3

private def adjust (a b A : ℝ) : Hom →ₗ[ℝ] Hom where
  toFun p := (p.1,p.2.1,(p.2.2-a*p.1-b*p.2.1)/A)
  map_add' p q := by ext <;> simp; ring
  map_smul' t p := by ext <;> simp; ring

lemma singular_normal (hF : F.irred) (ho : o ≠ 0) (hf : F.eval o = 0)
    (hs : ∀ v, polar F o v = 0) :
    ∃ (M : Hom →ₗ[ℝ] Hom) (k c d : ℝ), Function.Injective M ∧
      ∀ p : Hom, F.eval (M p) = singularForm k c d p := by
  obtain ⟨x,hx⟩ := has_second hF ho hf hs
  have hn : ∀ t : ℝ, x ≠ t • o := by
    intro t e
    apply hx
    rw [e, ← one_smul ℝ o,polar_scale,one_smul,hs]
    ring
  obtain ⟨w,hw⟩ := outside_pair o x
  let A := polar F x o
  let l := mixed F x w o / (2*A)
  let y := w - l • x
  have hy : ¬spans o x y := by
    rintro ⟨s,t,h⟩
    apply hw
    refine ⟨s,t+l,?_⟩
    rw [add_smul,← add_assoc,← h]
    exact (sub_add_cancel _ _).symm
  have ha : A ≠ 0 := hx
  have hm : mixed F x y o = 0 := by
    have he : mixed F x y o = mixed F x w o - 2*l*A := by
      simp only [mixed,y,A,polar,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
      ring
    rw [he,show 2*l*A=l*(2*A) by ring,show l*(2*A) = _ from div_mul_cancel₀ _ (mul_ne_zero two_ne_zero ha)]
    ring
  let a := F.eval x
  let b := polar F x y
  let k := polar F y o / A
  let M := (Frame x y o).comp (adjust a b A)
  refine ⟨M,k,polar F y x - a*k,F.eval y - b*k,?_,?_⟩
  · have h := (independent_three _ _ _ ho hn hy).1
    rw [injective_iff_map_eq_zero]
    rintro ⟨r,s,t⟩ he
    have eq : Frame o x y ((t-a*r-b*s)/A,r,s) = Frame o x y 0 := by
      change r • x + s • y + ((t-a*r-b*s)/A) • o = 0 at he
      rw [map_zero,frame_apply,add_assoc]
      exact (add_comm _ _).trans he
    have ee := h eq
    simp at ee
    obtain ⟨hh,rfl,rfl⟩ := ee
    simp [ha] at hh
    simp [hh]
  · rintro ⟨r,s,t⟩
    change F.eval (Frame x y o (r,s,(t-a*r-b*s)/A)) = _
    rw [frame_eval,hf,hs,hs,hm]
    simp only [singularForm,k,a,b]
    unfold A at *
    field_simp
    ring

private lemma flex_root {k c d : ℝ} (hc : c ≠ 0) :
    ∃ t : ℝ, c*t^3 + 3*d*t^2 - 3*k*c*t - k*d = 0 := by
  let f := fun p : ℝ × ℝ =>
    c*p.1^3+3*d*p.1^2*p.2-3*k*c*p.1*p.2^2-k*d*p.2^3
  obtain ⟨⟨x,y⟩,hs,h⟩ := odd_circle f (by unfold f; fun_prop)
    (by intro p _; simp only [f,Prod.fst_neg,Prod.snd_neg]; ring)
  dsimp only [f] at h hs
  have hy : y ≠ 0 := by
    intro he
    rw [he] at h hs
    simp [hc] at h
    norm_num [h] at hs
  refine ⟨x/y,?_⟩
  field_simp
  linear_combination h

private lemma suitable {k c d : ℝ} (hc : c ≠ 0)
    (h : ∀ t : ℝ, t^2+k = 0 → c*t+d ≠ 0) :
    ∃ t s r : ℝ, (t^2+k)*s + c*t + d = 0 ∧ (t^2+k)*r + 2*t*s+c = 0 ∧ s+2*t*r = 0 := by
  have hh : ∃ t : ℝ, t^2+k ≠ 0 ∧ c*t^3+3*d*t^2-3*k*c*t-k*d=0 := by
    by_cases hk : k = 0
    · subst k
      have hd : d ≠ 0 := by simpa using h 0 (by ring)
      refine ⟨-3*d/c,by simp [hc,hd],?_⟩
      field_simp
      ring
    obtain ⟨t,he⟩ := flex_root (k := k) (d := d) hc
    refine ⟨t,?_,he⟩
    intro eq
    have ht : t ≠ 0 := fun e => hk (by rw [e] at eq; simpa using eq)
    apply mul_ne_zero (pow_ne_zero 2 ht) (h t eq)
    linear_combination he/4 + (3*c*t+d)/4*eq
  obtain ⟨t,ht,he⟩ := hh
  refine ⟨t,-(c*t+d)/(t^2+k),(c*t^2+2*t*d-c*k)/(t^2+k)^2,?_,?_,?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    linear_combination he

lemma singular_flex (hF : F.irred) (ho : o ≠ 0) (hf : F.eval o = 0)
    (hs : ∀ v, polar F o v = 0) : HasFlex F := by
  obtain ⟨M,k,c,d,hi,h⟩ := singular_normal hF ho hf hs
  have hp (u v : Hom) : polar F (M u) (M v) =
      (singularForm k c d (u+v) - singularForm k c d (u-v) - 2*singularForm k c d v)/2 := by
    rw [eval_polar,← map_add,← map_sub,h,h,h]
  have hn (v : Hom) (hv : v ≠ 0) : M v ≠ 0 :=
    fun e => hv (hi (e.trans (map_zero M).symm))
  by_cases hc : c = 0
  · subst c
    refine flex_of_independent hF (o := M (1,0,0)) (x := M (0,1,0)) (z := M (0,0,1))
      (hn _ (by simp)) (by rw [h]; norm_num [singularForm]) ?_ ?_ ?_ ?_
    · rw [hp]; norm_num [singularForm]
    · rw [hp]; norm_num [singularForm]; ring
    · rw [hp]; norm_num [singularForm]
    · intro a e
      rw [← map_smul] at e
      simpa using congrArg (fun p : Hom => p.2.1) (hi e)
  have no : ∀ t : ℝ, t^2+k = 0 → c*t+d ≠ 0 := by
    intro t ht he
    have ne : ∀ a : ℝ, M (t,1,0) ≠ a • M (0,0,1) := by
      intro a e
      rw [← map_smul] at e
      simpa using congrArg (fun p : Hom => p.2.1) (hi e)
    obtain ⟨a,b,hab⟩ := hF _ _ (hn (0,0,1) (by simp)) ne
    apply hab
    rw [← map_smul,← map_smul,← map_add,h]
    simp only [singularForm,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination a*b^2*ht + b^3*he
  obtain ⟨t,s,r,h₁,h₂,h₃⟩ := suitable hc no
  refine flex_of_independent hF (o := M (t,1,s)) (x := M (1,0,r)) (z := M (0,0,1))
    (hn _ (by simp)) ?_ ?_ ?_ ?_ ?_
  · simpa [h,singularForm] using h₁
  · rw [hp]
    simp only [singularForm,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
    intro e
    have he : t^2+k = 0 := by linear_combination e
    apply no t he
    linear_combination h₁ - s*he
  · rw [hp]
    simp only [singularForm,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
    linear_combination h₂
  · rw [hp]
    simp only [singularForm,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
    linear_combination h₃
  · intro a e
    rw [← map_smul] at e
    have hh := hi e
    have ha : a = 0 := by simpa using (congrArg (fun p : Hom => p.2.1) hh).symm
    simp [ha] at hh

/-- Every irreducible real ternary cubic has a smooth real flex. -/
theorem real_flex (hF : F.irred) : HasFlex F := by
  by_cases h : ∀ u : Hom, u ≠ 0 → F.eval u = 0 → ∃ z, polar F u z ≠ 0
  · exact smooth_flex hF h
  push Not at h
  obtain ⟨u,hu,hf,hs⟩ := h
  exact singular_flex hF hu hf hs

end Orchard
