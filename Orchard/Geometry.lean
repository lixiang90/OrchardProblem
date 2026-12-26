module

public import Orchard.Regular

/-! Geometric inputs to the counting argument. Their proofs are given in
LocalCover and GroupLaw. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Orchard

abbrev Hom := ℝ × ℝ × ℝ
def liftPt (p : Point) : Hom := (p.1,p.2,1)

/-- Cubic forms represented by trilinear forms evaluated on the diagonal. -/
structure CubicForm where
  tri : Hom →ₗ[ℝ] Hom →ₗ[ℝ] Hom →ₗ[ℝ] ℝ
  nonzero : ∃ v, tri v v v ≠ 0

def CubicForm.eval (F : CubicForm) (v : Hom) := F.tri v v v

/-- A real homogeneous cubic is reducible iff it contains a real projective line. -/
def CubicForm.irred (F : CubicForm) : Prop :=
  ∀ u v : Hom, u ≠ 0 → (∀ t : ℝ, v ≠ t • u) →
    ∃ a b : ℝ, F.eval (a • u + b • v) ≠ 0

def CubicForm.smooth (F : CubicForm) (p : Point) : Prop :=
  let u := liftPt p
  ∃ v, F.tri v u u + F.tri u v u + F.tri u u v ≠ 0

def onCubic (P : Finset Point) (F : CubicForm) :=
  P.filter fun p => F.eval (liftPt p) = 0

def regularPart (P : Finset Point) (F : CubicForm) :=
  (onCubic P F).filter F.smooth

def IsLine (l : Flat) : Prop := ∃ a b : Point, a ≠ b ∧ joinPair (a,b) = l

/-- At most k lines cover all points outside an exceptional set of size ≤ b. -/
def LineCover (P : Finset Point) (k b : ℕ) : Prop :=
  ∃ T : Finset Flat, T.card ≤ k ∧ (∀ l ∈ T, IsLine l) ∧
    (P \ T.biUnion (onLine P)).card ≤ b

def AlmostCubic (P : Finset Point) (k : ℕ) : Prop :=
  ∃ F : CubicForm, F.irred ∧ (P \ onCubic P F).card ≤ k

/-- Weakened Proposition 5.3, K = 1. In (ii) we discard everything about
the conic except the upper bound on its population. -/
def IntermediateStructure : Prop :=
  ∀ P : Finset Point, N P 2 ≤ P.card →
    AlmostCubic P (2^75) ∨ LineCover P (2^64) (P.card / 2 + 2^76) ∨
      LineCover P (2^16) (2^87)

/-- Finite consequences of the real cubic group law. The six-tangent bound
is derived by a polynomial discriminant in the Tangents module. -/
def RealCubicFacts : Prop :=
  ∀ (F : CubicForm), F.irred → ∀ P : Finset Point,
    (onCubic P F \ regularPart P F).card ≤ 1 ∧
    ∃ (G : Type) (_ : AddCommGroup G) (C : Chords (regularPart P F) G),
      TorsionBounds C.labels ∧ ∀ p ∈ P \ regularPart P F, C.Pencil p

lemma cubic_data (facts : RealCubicFacts) {P : Finset Point} {k : ℕ}
    (hc : AlmostCubic P k) :
    ∃ A ⊆ P, (P \ A).card ≤ k + 1 ∧
      ∃ (G : Type) (_ : AddCommGroup G) (C : Chords A G),
        TorsionBounds C.labels ∧ ∀ p ∈ P \ A, C.Pencil p := by
  obtain ⟨F,hF,he⟩ := hc
  obtain ⟨hs,hl⟩ := facts F hF P
  have h : P \ regularPart P F ⊆ (P \ onCubic P F) ∪ (onCubic P F \ regularPart P F) := by
    intro p hp
    simp only [mem_sdiff,mem_union] at *
    by_cases ht : p ∈ onCubic P F <;> tauto
  exact ⟨regularPart P F, (filter_subset _ _).trans (filter_subset _ _),
    (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add he hs)),hl⟩

lemma cover_data {P : Finset Point} {k b : ℕ} (h : LineCover P k b)
    (hk : k ≤ 2^64) (hb : 2*b ≤ P.card + 2^88) : CoverCase P := by
  obtain ⟨T,hT,hL,he⟩ := h
  let U := T.filter fun l => l ∈ spanned P
  have hs : U ⊆ spanned P := fun l hl => (mem_filter.mp hl).2
  have hc : ∀ l ∈ T, l ∉ spanned P → (onLine P l).card ≤ 1 := by
    intro l hl hn
    by_contra! hh
    obtain ⟨a,b,ne,e⟩ := hL l hl
    have hx : l ∈ spanned ({a,b} : Finset Point) := by
      rw [← e]
      exact join_mem (by simp) (by simp) ne
    exact hn (mem_spanned_of_two hx hh)
  have hv : ∑ l ∈ T with l ∉ spanned P, (onLine P l).card ≤ k := by
    have hu := sum_le_card_nsmul (T.filter fun l => l ∉ spanned P)
      (fun l => (onLine P l).card) 1 (fun l hl => hc l (mem_filter.mp hl).1 (mem_filter.mp hl).2)
    rw [smul_eq_mul,mul_one] at hu
    exact hu.trans ((card_filter_le _ _).trans hT)
  have hsum := sum_filter_add_sum_filter_not T (fun l => l ∈ spanned P)
    (fun l => (onLine P l).card)
  have h0 := card_le_card_sdiff_add_card (s := P) (t := T.biUnion (onLine P))
  have h1 := card_biUnion_le (s := T) (t := onLine P)
  refine ⟨U,hs,(card_filter_le _ _).trans (hT.trans hk),?_⟩
  dsimp only [U]
  norm_num at hk hb ⊢
  omega

theorem to_geometry (s : IntermediateStructure) (facts : RealCubicFacts) : GeometricInput := by
  intro P hP
  rcases s P hP with h|h|h
  · exact Or.inl (cubic_data facts h)
  · exact Or.inr (cover_data h le_rfl (by norm_num; omega))
  · exact Or.inr (cover_data h (by norm_num) (by norm_num))

/-- Theorem 1.3, conditional only on the displayed external geometry. -/
theorem theorem_1_3_of_geometry (s : IntermediateStructure) (facts : RealCubicFacts) : OrchardFrom coarseThreshold :=
  orchard_of_geometry (to_geometry s facts)

end Orchard
