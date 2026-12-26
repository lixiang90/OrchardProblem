module

public import Orchard.Structure

/-! Separating Bézout and the real group law from elementary projective
geometry. The derivative is independent of the choice of trilinear tensor. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Orchard
variable {F : CubicForm} {P : Finset Point} {x y z p : Point} {v : Hom}

def polar (F : CubicForm) (u v : Hom) : ℝ :=
  F.tri v u u + F.tri u v u + F.tri u u v

lemma expand_cubic (F : CubicForm) (u v : Hom) (s t : ℝ) :
    F.eval (s • u + t • v) =
      s^3 * F.eval u + s^2*t * polar F u v + s*t^2 * polar F v u + t^3 * F.eval v := by
  simp only [CubicForm.eval,polar,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

lemma lift_nonzero (p : Point) : liftPt p ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg (fun v : Hom => v.2.2) h : (1 : ℝ) = 0)

lemma lift_cancel {s : ℝ} (h : liftPt x = s • liftPt y) : x = y := by
  have he := congrArg (fun v : Hom => v.2.2) h
  simp only [liftPt,Prod.smul_snd, smul_eq_mul,mul_one] at he
  rw [← he, one_smul] at h
  exact Prod.ext (congrArg (fun v : Hom => v.1) h) (congrArg (fun v : Hom => v.2.1) h)

lemma at_most_one_singular (hF : F.irred) (P : Finset Point) :
    (onCubic P F \ regularPart P F).card ≤ 1 := by
  have hs : ∀ x ∈ onCubic P F \ regularPart P F,
      F.eval (liftPt x) = 0 ∧ ∀ v, polar F (liftPt x) v = 0 := by
    intro x hx
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
    exact ⟨(mem_filter.mp ha).2,fun v => by_contra fun h =>
      hn (mem_filter.mpr ⟨ha,⟨v,h⟩⟩)⟩
  apply card_le_one.mpr
  intro x hx y hy
  by_contra hne
  obtain ⟨a,b,h⟩ := hF (liftPt x) (liftPt y) (lift_nonzero x)
    (fun _ h => hne (lift_cancel h).symm)
  obtain ⟨fx,px⟩ := hs x hx
  obtain ⟨fy,py⟩ := hs y hy
  apply h
  rw [expand_cubic,fx,fy,px,py]
  ring

lemma polar_scale (F : CubicForm) (u v : Hom) (s t : ℝ) :
    polar F (s • u) (t • v) = s^2*t*polar F u v := by
  simp only [polar,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

lemma regular_of_rep {G : Type} [AddCommGroup G] (D : GroupChart F G) (g : G)
    (hp : p ∈ P) (he : samePoint (liftPt p) (D.rep g)) : p ∈ regularPart P F := by
  obtain ⟨t,ht,he⟩ := he
  obtain ⟨_,hf,w,hw⟩ := D.points g
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hp,?_⟩, ?_⟩
  · rw [he]
    unfold CubicForm.eval at *
    simp only [map_smul, LinearMap.smul_apply,smul_eq_mul,hf,mul_zero]
  · refine ⟨w,?_⟩
    change polar F (liftPt p) w ≠ 0
    rw [he, ← one_smul ℝ w, polar_scale]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ht) one_ne_zero) hw

def spans (u v w : Hom) : Prop := ∃ a b : ℝ, w = a • u + b • v

lemma spans_scale {u v w : Hom} {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    spans (a • u) (b • v) (c • w) ↔ spans u v w := by
  constructor
  · rintro ⟨s,t,h⟩
    refine ⟨c⁻¹ * (s * a),c⁻¹ * (t * b),?_⟩
    simp only [mul_smul]
    rw [← smul_add, ← h, inv_smul_smul₀ hc]
  · rintro ⟨s,t,rfl⟩
    refine ⟨c*s/a,c*t/b,?_⟩
    rw [smul_add, smul_smul (c*s/a), smul_smul (c*t/b),div_mul_cancel₀ _ ha,div_mul_cancel₀ _ hb,
      mul_smul,mul_smul]

lemma mem_iff_spans : z ∈ joinPair (x,y) ↔ spans (liftPt x) (liftPt y) (liftPt z) := by
  change z ∈ line[ℝ,x,y] ↔ _
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨1-t,t,?_⟩
    rw [AffineMap.lineMap_apply_module]
    ext <;> simp [liftPt]
  · rintro ⟨s,t,h⟩
    have he := congrArg (fun v : Hom => v.2.2) h
    simp only [liftPt,Prod.snd_add,Prod.smul_snd,smul_eq_mul,mul_one] at he
    refine ⟨t,?_⟩
    rw [AffineMap.lineMap_apply_module, show 1-t=s by linarith]
    exact Prod.ext (congrArg (fun v : Hom => v.1) h.symm) (congrArg (fun v : Hom => v.2.1) h.symm)

def otherEnd (p : Point) (v : Hom) : Point :=
  (v.1 - v.2.2*p.1 + p.1, v.2.1 - v.2.2*p.2 + p.2)

lemma other_mem (hp : p ∈ joinPair (x,y)) (hv : spans (liftPt x) (liftPt y) v) :
    otherEnd p v ∈ joinPair (x,y) := by
  obtain ⟨s,t,h⟩ := mem_iff_spans.mp hp
  obtain ⟨a,b,rfl⟩ := hv
  apply mem_iff_spans.mpr
  refine ⟨a+(1-(a+b))*s,b+(1-(a+b))*t,?_⟩
  let w := a • liftPt x + b • liftPt y
  have e : liftPt (otherEnd p w) = w + (1-(a+b)) • liftPt p := by
    dsimp [otherEnd,w,liftPt]
    ext <;> simp <;> ring
  rw [e,h]
  unfold w
  rw [add_smul,add_smul,smul_add,mul_smul,mul_smul]
  abel

lemma other_ne {G : Type} [AddCommGroup G] (D : GroupChart F G) (g : G)
    (hp : p ∈ P \ regularPart P F) : p ≠ otherEnd p (D.rep g) := by
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  intro h
  let w := D.rep g
  have e : w = w.2.2 • liftPt p := by
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change p.1 = w.1 - w.2.2*p.1 + p.1 at h₁
    change p.2 = w.2.1 - w.2.2*p.2 + p.2 at h₂
    ext <;> simp [liftPt] <;> linarith
  have hw : w.2.2 ≠ 0 := fun ht => (D.points g).1 (e.trans (by rw [ht,zero_smul]))
  apply hn (regular_of_rep D g hp ⟨(w.2.2)⁻¹,inv_ne_zero hw,?_⟩)
  exact ((inv_smul_eq_iff₀ hw).mpr e).symm

/-- Group law and the two elementary torsion consequences of Theorem 2.5. -/
def RealGroupLaw : Prop :=
  ∀ F : CubicForm, F.irred → ∃ (G : Type) (_ : AddCommGroup G),
    Nonempty (GroupChart F G) ∧ ∀ B : Finset G, TorsionBounds B

lemma polar_line {u v w : Hom} (hu : F.eval u = 0) (hv : polar F u v = 0)
    (hs : spans u v w) : polar F u w = 0 := by
  obtain ⟨a,b,rfl⟩ := hs
  unfold CubicForm.eval at hu
  unfold polar at *
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hu]
  linear_combination b * hv

namespace GroupChart
variable {G : Type} [AddCommGroup G] (D : GroupChart F G)

lemma label (P : Finset Point) :
    ∃ C : Chords (regularPart P F) G,
      ∀ x ∈ regularPart P F, samePoint (liftPt x) (D.rep (C.lab x)) := by
  have h : ∀ x ∈ regularPart P F, ∃ g, samePoint (liftPt x) (D.rep g) := by
    intro x hx
    obtain ⟨hx,hs⟩ := mem_filter.mp hx
    exact D.onto _ (lift_nonzero x) (mem_filter.mp hx).2 hs
  choose! f hf using h
  have hi : Set.InjOn f (regularPart P F) := by
    intro x hx y hy he
    obtain ⟨a,_,ha⟩ := hf x hx
    obtain ⟨b,hb,hy⟩ := hf y hy
    rw [he] at ha
    apply lift_cancel (s := a/b)
    rw [ha,hy,smul_smul,div_mul_cancel₀ _ hb]
  refine ⟨⟨f,hi,?_⟩,hf⟩
  intro x hx y hy z hz hxy hzx hzy
  have he := D.chord (f x) (f y) (f z) (fun h => hxy (hi hx hy h))
    (fun h => hzx (hi hz hx h)) (fun h => hzy (hi hz hy h))
  obtain ⟨a,ha,ha'⟩ := hf _ hx
  obtain ⟨b,hb,hb'⟩ := hf _ hy
  obtain ⟨c,hc,hc'⟩ := hf _ hz
  rw [mem_iff_spans,ha',hb',hc',spans_scale ha hb hc]
  exact he

lemma complete {A : Finset Point} (C : Chords A G)
    (hf : ∀ x ∈ A, samePoint (liftPt x) (D.rep (C.lab x)))
    (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y) :
    spans (liftPt x) (liftPt y) (D.rep (third (C.lab x) (C.lab y))) := by
  obtain ⟨a,ha,ha'⟩ := hf _ hx
  obtain ⟨b,hb,hb'⟩ := hf _ hy
  rw [ha',hb']
  have e := spans_scale (u := D.rep (C.lab x)) (v := D.rep (C.lab y))
    (w := D.rep (third (C.lab x) (C.lab y))) ha hb (show (1 : ℝ) ≠ 0 from one_ne_zero)
  rw [one_smul] at e
  rw [e]
  by_cases he : third (C.lab x) (C.lab y) = C.lab x
  · rw [he]
    exact ⟨1,0,by simp⟩
  by_cases he' : third (C.lab x) (C.lab y) = C.lab y
  · rw [he']
    exact ⟨0,1,by simp⟩
  exact (D.chord _ _ _ (fun e => ne (C.inj hx hy e)) he he').mpr rfl

end GroupChart
end Orchard
