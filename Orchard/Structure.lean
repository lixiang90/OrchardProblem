module

public import Orchard.Geometry

/-! Models and the structure theorems, in an affine chart of the real
projective plane. All comparison sets are represented in the same chart.
A finite union of finite projective sets admits such a chart. -/
@[expose] public section
noncomputable section
open Real Finset
open scoped Classical
namespace Orchard

def samePoint (u v : Hom) : Prop := ∃ t : ℝ, t ≠ 0 ∧ u = t • v

def vertex (m j : ℕ) : Hom := (cos (2*π*j/m), sin (2*π*j/m), 1)
def direction (m j : ℕ) : Hom := (-sin (π*j/m), cos (π*j/m), 0)

def PolygonModel (X : Finset Point) : Prop :=
  ∃ (m : ℕ) (M : Hom ≃ₗ[ℝ] Hom), X.card = 2*m ∧
    ∀ x ∈ X, ∃ j < m, samePoint (M (liftPt x)) (vertex m j) ∨
                         samePoint (M (liftPt x)) (direction m j)

def LineModel (X : Finset Point) : Prop :=
  ∃ l, IsLine l ∧ ∀ x ∈ X, x ∈ l

/-- The real nonsingular locus of a cubic with the chord group law.
The last clause includes tangency via the derivative at u. -/
structure GroupChart (F : CubicForm) (G : Type) [AddCommGroup G] where
  rep : G → Hom
  points : ∀ g, rep g ≠ 0 ∧ F.eval (rep g) = 0 ∧
    ∃ v, F.tri v (rep g) (rep g) + F.tri (rep g) v (rep g) + F.tri (rep g) (rep g) v ≠ 0
  unique : ∀ g g', samePoint (rep g) (rep g') → g = g'
  onto : ∀ u, u ≠ 0 → F.eval u = 0 →
    (∃ v, F.tri v u u + F.tri u v u + F.tri u u v ≠ 0) → ∃ g, samePoint u (rep g)
  chord : ∀ a b c, a ≠ b → c ≠ a → c ≠ b →
    ((∃ s t : ℝ, rep c = s • rep a + t • rep b) ↔ c = third a b)
  tangent : ∀ a b, a ≠ b →
    (F.tri (rep b) (rep a) (rep a) + F.tri (rep a) (rep b) (rep a) +
       F.tri (rep a) (rep a) (rep b) = 0 ↔ b = third a a)

def CosetModel (X : Finset Point) : Prop :=
  ∃ F : CubicForm, F.irred ∧
    ∃ (G : Type) (_ : AddCommGroup G) (D : GroupChart F G) (C : Chords X G)
        (H : AddSubgroup G) (g : G),
      (H : Set G).Finite ∧ g + g + g ∈ H ∧
      (∀ x ∈ X, F.eval (liftPt x) = 0 ∧ samePoint (liftPt x) (D.rep (C.lab x))) ∧
      ∀ a, a ∈ C.labels ↔ a - g ∈ H

def Model (X : Finset Point) := LineModel X ∨ PolygonModel X ∨ CosetModel X

def Large (P : Finset Point) (K : ℝ) (c : ℕ) :=
  exp (exp (c * K ^ c)) ≤ (P.card : ℝ)

def Few (P : Finset Point) (K : ℝ) := (N P 2 : ℝ) ≤ K * P.card

/-- Using a common affine chart for the given set and the model may
require moving both. Incidence invariants are proved in Transport. -/
structure View (P Q : Finset Point) where
  M : Hom ≃ₗ[ℝ] Hom
  f : Point → Point
  inj : Set.InjOn f P
  image : P.image f = Q
  change : ∀ x ∈ P, samePoint (M (liftPt x)) (liftPt (f x))

lemma View.size {P Q : Finset Point} (v : View P Q) : Q.card = P.card :=
  (congrArg card v.image).symm.trans (card_image_of_injOn v.inj)

def pullback (F : CubicForm) (M : Hom ≃ₗ[ℝ] Hom) : CubicForm where
  tri := (F.tri.compl₁₂ M.toLinearMap M.toLinearMap).compr₂
    (LinearMap.lcomp ℝ ℝ M.toLinearMap)
  nonzero := by
    obtain ⟨v,hv⟩ := F.nonzero
    refine ⟨M.symm v, ?_⟩
    change F.tri (M (M.symm v)) (M (M.symm v)) (M (M.symm v)) ≠ 0
    rwa [M.apply_symm_apply]

lemma View.pull {P Q : Finset Point} (v : View P Q) (F : CubicForm) :
    (P \ onCubic P (pullback F v.M)).card ≤ (Q \ onCubic Q F).card := by
  apply card_le_card_of_injOn v.f
  · intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨(show P.image v.f ⊆ Q from v.image.le) (mem_image_of_mem v.f hx),?_⟩
    intro he
    have h := (mem_filter.mp he).2
    apply hn
    refine mem_filter.mpr ⟨hx,?_⟩
    obtain ⟨s,_,hs⟩ := v.change x hx
    change F.eval (v.M (liftPt x)) = 0
    rw [hs]
    unfold CubicForm.eval at *
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,h,mul_zero]
  · exact v.inj.mono (fun _ h => (mem_sdiff.mp h).1)

/-- Forward statement of 1.5. Constants are uniform over K and P. -/
def FullStructure : Prop :=
  ∃ c B : ℕ, 1 ≤ c ∧ ∀ (K : ℝ), 0 < K → ∀ P : Finset Point, Large P K c → Few P K →
    ∃ Q X, Nonempty (View P Q) ∧ Model X ∧ ((edits X Q).card : ℝ) ≤ B * K

/-- 1.4, with a homogeneous cubic (possibly reducible). -/
def WeakStructure : Prop :=
  ∃ c B d : ℕ, 1 ≤ c ∧ ∀ (K : ℝ), 1 ≤ K → ∀ P : Finset Point, Large P K c → Few P K →
    ∃ F : CubicForm, ((P \ onCubic P F).card : ℝ) ≤ B * K ^ d

private def u₁ : Hom →ₗ[ℝ] ℝ := LinearMap.fst _ _ _
private def u₂ : Hom →ₗ[ℝ] ℝ := (LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)
private def u₃ : Hom →ₗ[ℝ] ℝ := (LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _)
private def tensor (x y z : Hom →ₗ[ℝ] ℝ) := x.smulRight (y.smulRight z)
private lemma tensor_apply (x y z : Hom →ₗ[ℝ] ℝ) (v : Hom) :
    tensor x y z v v v = x v * (y v * z v) := by
  simp [tensor, LinearMap.smulRight_apply]

variable {X P : Finset Point}

lemma line_cubic (h : LineModel X) :
    ∃ F : CubicForm, ∀ x ∈ X, F.eval (liftPt x) = 0 := by
  obtain ⟨_,⟨a,b,ne,rfl⟩,hx⟩ := h
  let L := (b.1-a.1) • (u₂ - a.2 • u₃) - (b.2-a.2) • (u₁ - a.1 • u₃)
  have he : ∀ v, L v = (b.1-a.1)*(v.2.1 - a.2*v.2.2) - (b.2-a.2)*(v.1 - a.1*v.2.2) :=
    fun _ => rfl
  have hn : ∃ v, L v ≠ 0 := by
    by_contra! hn
    have h₁ := hn (0,1,0)
    have h₂ := hn (1,0,0)
    simp only [he,mul_zero,sub_zero,mul_one,zero_sub,neg_eq_zero] at h₁ h₂
    exact ne (Prod.ext (sub_eq_zero.mp h₁).symm (sub_eq_zero.mp h₂).symm)
  obtain ⟨v,hv⟩ := hn
  refine ⟨⟨tensor L L L, ⟨v,by rw [tensor_apply]; exact mul_ne_zero hv (mul_ne_zero hv hv)⟩⟩,?_⟩
  intro x hm
  have hL : L (liftPt x) = 0 := by
    rw [he]
    simpa only [liftPt,area,mul_one] using (show area a b x = 0 from (mem_iff_area ne).mp (hx x hm))
  simp only [CubicForm.eval,tensor_apply,hL,mul_zero]

set_option synthInstance.maxSize 512 in
lemma polygon_cubic (h : PolygonModel X) :
    ∃ F : CubicForm, ∀ x ∈ X, F.eval (liftPt x) = 0 := by
  obtain ⟨m,M,_,hx⟩ := h
  let a := u₁.comp M.toLinearMap
  let b := u₂.comp M.toLinearMap
  let c := u₃.comp M.toLinearMap
  let T := tensor c a a + tensor c b b + tensor (-c) c c
  have ht : ∀ v, T v v v = (M v).2.2 * ((M v).1^2 + (M v).2.1^2 - (M v).2.2^2) := by
    intro v
    simp only [T, LinearMap.add_apply, tensor_apply, LinearMap.neg_apply]
    change (M v).2.2 * ((M v).1 * (M v).1) + (M v).2.2 * ((M v).2.1 * (M v).2.1) +
      (-(M v).2.2) * ((M v).2.2 * (M v).2.2) = _
    ring
  refine ⟨⟨T,⟨M.symm (0,0,1), by rw [ht,M.apply_symm_apply]; norm_num⟩⟩,?_⟩
  intro x h
  change T (liftPt x) (liftPt x) (liftPt x) = 0
  rw [ht]
  obtain ⟨j,_,he⟩ := hx x h
  rcases he with ⟨s,_,e⟩|⟨s,_,e⟩
  · rw [e]
    simp only [vertex,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one]
    have hc := sin_sq_add_cos_sq (2*π*j/m)
    linear_combination s^3 * hc
  · rw [e]
    simp [direction]

lemma model_cubic (h : Model X) :
    ∃ F : CubicForm, ∀ x ∈ X, F.eval (liftPt x) = 0 := by
  rcases h with h|h|⟨F,_,G,inst,D,C,H,g,_,_,hx,_⟩
  · exact line_cubic h
  · exact polygon_cubic h
  · exact ⟨F,fun x h => (hx x h).1⟩

lemma cubic_transfer (F : CubicForm) (h : ∀ x ∈ X, F.eval (liftPt x) = 0) :
    (P \ onCubic P F).card ≤ (edits X P).card := by
  apply card_le_card
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  exact mem_union_right _ (mem_sdiff.mpr ⟨hx,fun he => hn (mem_filter.mpr ⟨hx,h x he⟩)⟩)

/-- Theorem 1.4 follows from 1.5, even with exponent one in the error. -/
theorem theorem_1_4 (s : FullStructure) : WeakStructure := by
  obtain ⟨c,B,hc,hs⟩ := s
  refine ⟨c,B,1,hc,?_⟩
  intro K hK P hn hf
  obtain ⟨Q,X,⟨v⟩,hm,he⟩ := hs K (by linarith) P hn hf
  obtain ⟨F,h⟩ := model_cubic hm
  refine ⟨pullback F v.M,?_⟩
  rw [pow_one]
  exact (Nat.cast_le.mpr ((v.pull F).trans (cubic_transfer F h))).trans he

end Orchard
