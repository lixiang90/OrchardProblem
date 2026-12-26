module

public import Orchard.Conic

/-! Decompose a reducible cubic without using a polynomial factorization oracle.
Subtracting a rank-one projection onto a known zero plane yields a quadratic. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical

lemma line_at (a : Point) : ∃ l : Flat, IsLine l ∧ a ∈ l := by
  let b : Point := (a.1+1,a.2)
  exact ⟨joinPair (a,b),⟨a,b,by intro h; have hh := congrArg Prod.fst h; simp [b] at hh,rfl⟩,left_mem_affineSpan_pair _ _ _⟩

lemma line_at_two (a b : Point) : ∃ l : Flat, IsLine l ∧ a ∈ l ∧ b ∈ l := by
  by_cases he : a = b
  · obtain ⟨l,h,ha⟩ := line_at a
    exact ⟨l,h,ha,he ▸ ha⟩
  exact ⟨joinPair (a,b),⟨a,b,he,rfl⟩,left_mem_affineSpan_pair _ _ _,
    right_mem_affineSpan_pair _ _ _⟩

lemma linear_line {L : Lin} (hL : ∃ v, L v ≠ 0) :
    ∃ l : Flat, IsLine l ∧ ∀ x : Point, L (liftPt x) = 0 → x ∈ l := by
  by_cases h : ∃ a b, L (liftPt a) = 0 ∧ L (liftPt b) = 0 ∧ a ≠ b
  · obtain ⟨a,b,ha,hb,ne⟩ := h
    refine ⟨joinPair (a,b),⟨a,b,ne,rfl⟩,?_⟩
    intro p hp
    rw [mem_iff_spans]
    by_contra hn
    obtain ⟨w,hw⟩ := hL
    obtain ⟨⟨s,t,r⟩,rfl⟩ := (independent_three _ _ _ (lift_nonzero a)
      (fun _ e => ne (lift_cancel e).symm) hn).2 w
    simp [frame_apply,ha,hb,hp] at hw
  by_cases he : ∃ a, L (liftPt a) = 0
  · obtain ⟨a,ha⟩ := he
    obtain ⟨l,hl,hal⟩ := line_at a
    exact ⟨l,hl,fun x hx => (show a = x by by_contra hn; exact h ⟨a,x,ha,hx,hn⟩) ▸ hal⟩
  obtain ⟨l,h,_⟩ := line_at 0
  exact ⟨l,h,fun x hx => (he ⟨x,hx⟩).elim⟩

lemma strip_plane {u v : Hom} (hu : u ≠ 0) (hv : ∀ t : ℝ, v ≠ t • u) :
    ∃ (L : Lin) (w : Hom), L w = 1 ∧ ∀ p, spans u v (p - L p • w) := by
  obtain ⟨w,hw⟩ := outside_pair u v
  let M := LinearEquiv.ofBijective (Frame u v w) (independent_three u v w hu hv hw)
  let L := Interp.z.comp M.symm.toLinearMap
  have e (p : Hom) : L (M p) = p.2.2 := by simp [L,Interp.z]
  refine ⟨L,w,?_,?_⟩
  · have h : M (0,0,1) = w := by change Frame u v w _ = _; simp [frame_apply]
    exact h ▸ e (0,0,1)
  intro p
  obtain ⟨⟨a,b,c⟩,rfl⟩ := M.surjective p
  refine ⟨a,b,?_⟩
  rw [e]
  exact add_sub_cancel_right (a • u + b • v) (c • w)

private def quotient (T : Tri) (L : Lin) (w : Hom) : Quad :=
  let B : Hom →ₗ[ℝ] Hom := LinearMap.id - L.smulRight w
  LinearMap.mk₂ ℝ (fun a b => T w a b + T (B a) w b + T (B a) (B b) w)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

lemma cubic_factor {F : CubicForm} (h : ¬ F.irred) :
    ∃ (L : Lin) (Q : Quad), (∃ v, L v ≠ 0) ∧ (∃ v, Q v v ≠ 0) ∧
      ∀ p, F.eval p = L p * Q p p := by
  unfold CubicForm.irred at h
  push Not at h
  obtain ⟨u,v,hu,hv,he⟩ := h
  obtain ⟨L,w,hw,hs⟩ := strip_plane hu hv
  let Q := quotient F.tri L w
  have eq (p) : F.eval p = L p * Q p p := by
    have hz : F.eval (p - L p • w) = 0 := by
      obtain ⟨s,t,h⟩ := hs p
      rw [h,he]
    change F.eval p = L p * (F.tri w p p + F.tri (p-L p • w) w p +
      F.tri (p-L p • w) (p-L p • w) w)
    simp only [CubicForm.eval,map_sub,map_smul,LinearMap.sub_apply,
      LinearMap.smul_apply,smul_eq_mul] at hz ⊢
    linear_combination hz
  obtain ⟨x,hx⟩ := F.nonzero
  exact ⟨L,Q,⟨w,by rw [hw]; exact one_ne_zero⟩,
    ⟨x,fun e => hx ((eq x).trans (by rw [e,mul_zero]))⟩,eq⟩

lemma quad_classify (Q : Quad) (hq : ∃ v, Q v v ≠ 0) :
    (∃ D : Conic, D.Q = Q) ∨
    ∃ l m : Flat, IsLine l ∧ IsLine m ∧
      ∀ p : Point, Q (liftPt p) (liftPt p) = 0 → p ∈ l ∨ p ∈ m := by
  by_cases h : ∀ a b c : Point, Q (liftPt a) (liftPt a) = 0 → Q (liftPt b) (liftPt b) = 0 →
      Q (liftPt c) (liftPt c) = 0 → a ≠ b → c ≠ a → c ≠ b → c ∉ joinPair (a,b)
  · exact Or.inl ⟨⟨Q,hq,h⟩,rfl⟩
  right
  push Not at h
  obtain ⟨a,b,c,ha,hb,hc,ne,na,nb,hl⟩ := h
  obtain ⟨s,t,he⟩ := mem_iff_spans.mp hl
  have hs : s ≠ 0 := by
    intro e
    rw [e,zero_smul,zero_add] at he
    exact nb (lift_cancel he)
  have ht : t ≠ 0 := by
    intro e
    rw [e,zero_smul,add_zero] at he
    exact na (lift_cancel he)
  have hm : Q (liftPt a) (liftPt b) + Q (liftPt b) (liftPt a) = 0 := by
    rw [he] at hc
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,ha,hb] at hc
    apply (mul_eq_zero.mp (show s*t*(Q (liftPt a) (liftPt b) + Q (liftPt b) (liftPt a)) = 0
      by linear_combination hc)).resolve_left (mul_ne_zero hs ht)
  obtain ⟨L,w,hw,hL⟩ := strip_plane (lift_nonzero a) (v := liftPt b)
    (fun _ h => ne (lift_cancel h).symm)
  let R : Lin := Q w + Q.flip w - (Q w w) • L
  have hr (p) : Q p p = L p * R p := by
    have hz : Q (p-L p • w) (p-L p • w) = 0 := by
      obtain ⟨x,y,hx⟩ := hL p
      rw [hx]
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,ha,hb]
      linear_combination x*y*hm
    change Q p p = L p * (Q w p + Q p w - Q w w * L p)
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at hz
    linear_combination hz
  obtain ⟨l,hl,h₁⟩ := linear_line (L := L) ⟨w,by rw [hw]; exact one_ne_zero⟩
  obtain ⟨v,hv⟩ := hq
  obtain ⟨m,h',h₂⟩ := linear_line (L := R) ⟨v,fun e => hv ((hr v).trans (by rw [e,mul_zero]))⟩
  refine ⟨l,m,hl,h',?_⟩
  intro p hp
  rw [hr] at hp
  exact (mul_eq_zero.mp hp).imp (h₁ p) (h₂ p)

theorem cubic_classify (F : CubicForm) : F.irred ∨
    (∃ l : Flat, ∃ D : Conic, IsLine l ∧
      ∀ p, F.eval (liftPt p) = 0 → p ∈ l ∨ hasQ D p) ∨
    ∃ l m k : Flat, IsLine l ∧ IsLine m ∧ IsLine k ∧
      ∀ p, F.eval (liftPt p) = 0 → p ∈ l ∨ p ∈ m ∨ p ∈ k := by
  by_cases h : F.irred
  · exact Or.inl h
  obtain ⟨L,Q,hL,hQ,he⟩ := cubic_factor h
  obtain ⟨l,hl,he'⟩ := linear_line hL
  right
  rcases quad_classify Q hQ with ⟨D,rfl⟩|⟨m,k,hm,hk,h⟩
  · exact Or.inl ⟨l,D,hl,fun p hp => (mul_eq_zero.mp ((he _).symm.trans hp)).imp (he' p) id⟩
  exact Or.inr ⟨l,m,k,hl,hm,hk,fun p hp =>
    (mul_eq_zero.mp ((he _).symm.trans hp)).imp (he' p) (h p)⟩

end Orchard
