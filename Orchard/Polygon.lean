module

public import Orchard.Classification

/-! The exact polygon configuration of (1.1) in a common affine chart. -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Orchard

variable {m : ℕ} [NeZero m] {X : Finset Point}
open Param

def circ (i : ZMod m) : Hom := (cos (2*angle i),sin (2*angle i),1)
def infPt (i : ZMod m) : Hom := (-sin (angle i),cos (angle i),0)

structure Wheel (X : Finset Point) (m : ℕ) [NeZero m] where
  M : Hom ≃ₗ[ℝ] Hom
  V : ZMod m → Point
  D : ZMod m → Point
  vi : Function.Injective V
  di : Function.Injective D
  sep : ∀ i j, V i ≠ D j
  cover : ∀ x, x ∈ X ↔ (∃ i, V i = x) ∨ (∃ j, D j = x)
  vert : ∀ i, samePoint (M (liftPt (V i))) (circ i)
  dir : ∀ i, samePoint (M (liftPt (D i))) (infPt i)

lemma wheel_of_model (hX : PolygonModel X) (hn : 8 ≤ X.card) :
    ∃ m : ℕ, ∃ _ : NeZero m, X.card = 2*m ∧ Nonempty (Wheel X m) := by
  obtain ⟨m,M,hc,hx⟩ := hX
  let _ : NeZero m := ⟨by omega⟩
  let rep : Bool × ZMod m → Hom := fun a => if a.1 then circ a.2 else infPt a.2
  have he : ∀ x ∈ X, ∃ a, samePoint (M (liftPt x)) (rep a) := by
    intro x h
    obtain ⟨j,hj,h⟩ := hx x h
    have he : angle (j : ZMod m) = π * j / m := by
      rw [angle,ZMod.val_natCast_of_lt hj,mul_comm (j : ℝ)]
    rcases h with h|h
    · refine ⟨(true,j),?_⟩
      change samePoint _ (circ (j : ZMod m))
      rw [circ,he,show 2*(π*j/m)=2*π*j/m by ring]
      exact h
    · refine ⟨(false,j),?_⟩
      change samePoint _ (infPt (j : ZMod m))
      rw [infPt,he]
      exact h
  choose! tag ht using he
  have hi : Set.InjOn tag X := by
    intro x hx y hy e
    obtain ⟨a,_,ha⟩ := ht x hx
    obtain ⟨b,hb,hy⟩ := ht y hy
    apply lift_cancel (s := a/b)
    apply M.injective
    rw [map_smul,hy,ha,e,smul_smul,div_mul_cancel₀ _ hb]
  have hu : X.image tag = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn hi,card_univ,Fintype.card_prod,ZMod.card,Fintype.card_bool,hc]
  have hall : ∀ i, ∃ x ∈ X, tag x = i :=
    fun i => mem_image.mp (show i ∈ X.image tag by rw [hu]; exact mem_univ _)
  choose f hf he' using hall
  have hh : Function.Injective f := Function.LeftInverse.injective (g := tag) he'
  have repf : ∀ i, samePoint (M (liftPt (f i))) (rep i) := by
    intro i
    have h := ht (f i) (hf i)
    rwa [he'] at h
  refine ⟨m,inferInstance,hc,⟨⟨M,(fun i => f (true,i)),(fun i => f (false,i)),
    fun _ _ e => congrArg Prod.snd (hh e),fun _ _ e => congrArg Prod.snd (hh e),
    fun i j e => Bool.noConfusion (congrArg Prod.fst (hh e)),
    ?_,fun i => repf (true,i),fun i => repf (false,i)⟩⟩⟩
  intro x
  constructor
  · intro h
    have e := hi (hf (tag x)) h (he' (tag x))
    cases ht : (tag x) with
    | mk b i =>
      rw [ht] at e
      cases b
      · exact Or.inr ⟨i,e⟩
      · exact Or.inl ⟨i,e⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩) <;> exact hf _

lemma dir_span {i j : ZMod m} (h : i ≠ j) (v : Hom) :
    spans (infPt i) (infPt j) v ↔ v.2.2 = 0 := by
  constructor
  · rintro ⟨s,t,rfl⟩
    simp [infPt]
  · intro hv
    have hD := angle_ne h
    rw [sin_sub] at hD
    let d := sin (angle i) * cos (angle j) - cos (angle i)*sin (angle j)
    let s := (-v.1 * cos (angle j) - v.2.1 * sin (angle j)) / d
    let t := (v.1 * cos (angle i) + v.2.1 * sin (angle i)) / d
    have hs : s*d = -v.1*cos (angle j) - v.2.1*sin (angle j) := div_mul_cancel₀ _ hD
    have ht : t*d = v.1*cos (angle i) + v.2.1*sin (angle i) := div_mul_cancel₀ _ hD
    refine ⟨s,t,?_⟩
    unfold d at hs ht
    ext <;> simp only [infPt,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,hv,mul_zero,add_zero]
    · apply mul_left_cancel₀ hD
      linear_combination sin (angle i)*hs + sin (angle j)*ht
    · apply mul_left_cancel₀ hD
      linear_combination -cos (angle i)*hs - cos (angle j)*ht

lemma phase_chord (i j k : ZMod m) :
    sin (angle i + angle j - angle k) = 0 ↔ i+j=k := by
  have he : angle i + angle j - angle k = ((↑i.val + ↑j.val - ↑k.val : ℤ) : ℝ)*π/m := by
    simp only [angle, Int.cast_sub,Int.cast_add, Int.cast_natCast]
    ring
  rw [he,mod_pi]
  simp [sub_eq_zero]

lemma chord_cos (a b t : ℝ) :
    (cos (2*b)-cos (2*a))*cos t + (sin (2*b)-sin (2*a))*sin t =
      2*sin (a-b)*sin (a+b-t) := by
  let u := fun x => sin x ^ 2 + cos x ^ 2
  calc
    _ = (cos (2*b)*u a - cos (2*a)*u b)*cos t +
        (sin (2*b)*u a - sin (2*a)*u b)*sin t := by simp [u,sin_sq_add_cos_sq]
    _ = _ := by
      rw [show 2*b=b+b by ring, show 2*a=a+a by ring]
      simp only [u,cos_add,sin_add,sin_sub]
      ring

lemma chord_span (i j k : ZMod m) (ne : i ≠ j) :
    spans (circ i) (infPt k) (circ j) ↔ i + j = k := by
  rw [← phase_chord]
  have ha := chord_cos (angle i) (angle j) (angle k)
  constructor
  · rintro ⟨s,t,h⟩
    have h₁ := congrArg (fun v : Hom => v.1) h
    have h₂ := congrArg (fun v : Hom => v.2.1) h
    have h₃ := congrArg (fun v : Hom => v.2.2) h
    simp [circ,infPt] at h₁ h₂ h₃
    subst s
    apply (mul_eq_zero.mp (show 2*sin (angle i - angle j) *
        sin (angle i + angle j - angle k) = 0 by
      rw [← ha,h₁,h₂]
      ring)).resolve_left (mul_ne_zero two_ne_zero (angle_ne ne))
  · intro he
    rw [he,mul_zero] at ha
    by_cases h : cos (angle k) = 0
    · have hs : sin (angle k) ≠ 0 := by
        intro hz
        have := sin_sq_add_cos_sq (angle k)
        simp [hz,h] at this
      rw [h,mul_zero,zero_add] at ha
      have hb := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hs)
      refine ⟨1,(cos (2*angle i)-cos (2*angle j))/sin (angle k),?_⟩
      ext <;> simp [circ,infPt,h,hb]
      field_simp
      ring
    · refine ⟨1,(sin (2*angle j)-sin (2*angle i))/cos (angle k),?_⟩
      ext <;> simp [circ,infPt] <;> field_simp <;> first | ring1 | linear_combination ha

end Orchard
