module

public import Orchard.Discriminant

/-! The six-tangent bound for precisely the lines which could remove an
ordinary chord. A flex tangent without a second cubic point is irrelevant. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Orchard
namespace PencilPoly

variable {F : CubicForm} {x p q : Point}

lemma no_flex (hf : F.irred) (hx : F.eval (liftPt x) = 0)
    (hp : p ≠ x) (ht : polar F (liftPt x) (liftPt p) = 0)
    {y : Point} (hy : F.eval (liftPt y) = 0) (hne : y ≠ x)
    (hl : y ∈ joinPair (x,p)) :
    polar F (liftPt p) (liftPt x) ≠ 0 := by
  intro hb
  obtain ⟨a,b,he⟩ := mem_iff_spans.mp hl
  have hn : b ≠ 0 := by
    intro h
    rw [h,zero_smul,add_zero] at he
    exact hne (lift_cancel he)
  rw [he,expand_cubic,hx,ht,hb] at hy
  have hz : F.eval (liftPt p) = 0 := by
    simp only [mul_zero,zero_add] at hy
    exact (mul_eq_zero.mp hy).resolve_left (pow_ne_zero 3 hn)
  obtain ⟨s,t,hst⟩ := hf _ _ (lift_nonzero x) (fun _ h => hp (lift_cancel h))
  apply hst
  rw [expand_cubic,hx,hz,ht,hb]
  ring

def v (s : ℝ) : Hom := (1,s,0)
def diff (p q : Point) (s : ℝ) := q.2 - p.2 - s*(q.1-p.1)

/-- Choose a transversal through x that is neither tangent at x nor parallel
to any of a finite list of secants through p. -/
lemma slope (A : Finset Point) (hp : p ∉ A)
    (hx : F.eval (liftPt x) = 0) (hs : F.smooth x) :
    ∃ s : ℝ, polar F (liftPt x) (v s) ≠ 0 ∧ ∀ q ∈ A, diff p q s ≠ 0 := by
  let L := polar F (liftPt x)
  let e : Hom := (1,0,0)
  let f : Hom := (0,1,0)
  let bad := A.image (fun q => (q.2-p.2)/(q.1-p.1))
  obtain ⟨s,h⟩ := exists_notMem (insert (-L e / L f) bad)
  refine ⟨s,?_,?_⟩
  · have he : v s = (1:ℝ) • e + s • f := by ext <;> simp [v,e,f]
    rw [he,polar_target,one_mul]
    intro hz
    by_cases h₀ : L f = 0
    · have h₁ : L e = 0 := by change L e + s * L f = 0 at hz; simpa [h₀] using hz
      obtain ⟨w,hw⟩ := hs
      have hw' : w = (1:ℝ) • ((w.1-w.2.2*x.1) • e + (w.2.1-w.2.2*x.2) • f) +
          w.2.2 • liftPt x := by ext <;> simp [e,f,liftPt]
      have h₂ : L (liftPt x) = 0 := by
        change polar F _ _ = 0
        unfold polar
        unfold CubicForm.eval at hx
        rw [hx]; ring
      apply hw
      change L w = 0
      rw [hw']
      unfold L at *
      rw [polar_target,polar_target,h₀,h₁,h₂]
      ring
    apply h
    change L e + s * L f = 0 at hz
    exact mem_insert.mpr (Or.inl ((eq_div_iff h₀).mpr (by linarith)))
  intro q hq he
  unfold diff at he
  have hn : q.1-p.1 ≠ 0 := by
    intro hq₁
    rw [hq₁,mul_zero] at he
    have eq : q = p := Prod.ext (sub_eq_zero.mp hq₁) (by linarith)
    exact hp (eq ▸ hq)
  apply h
  exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨q,hq,(div_eq_iff hn).mpr (by linarith)⟩))

def crossAt (x : Point) (s t : ℝ) : Point := (x.1+t,x.2+t*s)

lemma lift_cross (x : Point) (s t : ℝ) : liftPt (crossAt x s t) = liftPt x + t • v s := by
  ext <;> simp [liftPt,crossAt,v]

lemma cross_ne {s : ℝ} (h : diff p x s ≠ 0) (t : ℝ) : p ≠ crossAt x s t := by
  intro e
  apply h
  subst p
  unfold diff crossAt
  dsimp
  ring

lemma cross_exists {s : ℝ} (h : diff p q s ≠ 0) (x : Point) :
    ∃ t : ℝ, spans (liftPt q) (liftPt p) (liftPt x + t • v s) := by
  let a := diff p x s / diff p q s
  have he : a * diff p q s = diff p x s := div_mul_cancel₀ _ h
  unfold diff at he
  refine ⟨p.1+a*(q.1-p.1)-x.1, a,1-a,?_⟩
  ext <;> simp [liftPt,v] <;> first | ring1 | linear_combination -he

/-- Distinct tangent lines through a fixed point give distinct real roots
of a nonzero polynomial of degree at most six. -/
theorem six {T : Finset Flat} {A : Finset Point} (hp : p ∉ A)
    (h : ∀ l ∈ T, ∃ q ∈ A, joinPair (p,q) = l ∧ F.eval (liftPt q) = 0 ∧
      F.smooth q ∧ polar F (liftPt q) (liftPt p) = 0 ∧ polar F (liftPt p) (liftPt q) ≠ 0) :
    T.card ≤ 6 := by
  by_cases h₀ : T.Nonempty
  · obtain ⟨l,hl⟩ := h₀
    obtain ⟨x,hx,_,hx₀,hs,ht,hb⟩ := h l hl
    obtain ⟨s,hd,hdiff⟩ := slope A hp hx₀ hs
    let R := equation F (liftPt p) (liftPt x) (v s)
    have hr : R ≠ 0 := equation_ne hb hd
    choose! q hq hq' using h
    choose! t ht' using fun l (hl : l ∈ T) => cross_exists (hdiff _ (hq l hl)) x
    have e : ∀ l ∈ T, joinPair (p,crossAt x s (t l)) = l := by
      intro l hl
      have ne : p ≠ q l := fun e => hp (e.symm ▸ hq l hl)
      have m : crossAt x s (t l) ∈ joinPair (q l,p) := by
        rw [mem_iff_spans,lift_cross]
        exact ht' l hl
      have n : joinPair (q l,p) = l :=
        (AffineSubspace.affineSpan_pair_comm (k := ℝ)).trans (hq' l hl).1
      have hs' : joinPair (q l,p) ∈ spanned (insert p A) :=
        join_mem (mem_insert_of_mem (hq l hl)) (mem_insert_self _ _) ne.symm
      exact (join_eq hs' (right_mem_affineSpan_pair _ _ _) m
        (cross_ne (hdiff x hx) _)).trans n
    have hi : Set.InjOn t T := by
      intro l hl k hk he
      exact (e l hl).symm.trans ((congrArg (fun a => joinPair (p,crossAt x s a)) he).trans (e k hk))
    have hm : Set.MapsTo t T R.roots.toFinset := by
      intro l hl
      obtain ⟨_,hf,_,hc,_⟩ := hq' l hl
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr).mpr
        (equation_zero hx₀ ht hf hc (ht' l hl)))
    exact (card_le_card_of_injOn t hm hi).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' R).trans (degree_bound _ _ _ _)))
  · rw [not_nonempty_iff_eq_empty.mp h₀,card_empty]
    exact Nat.zero_le _

end PencilPoly

namespace GroupChart
variable {G : Type} [AddCommGroup G] {P : Finset Point} {p : Point} {F : CubicForm}
variable (D : GroupChart F G)

lemma bound_polar (hF : F.irred)
    (C : Chords (regularPart P F) G)
    (hf : ∀ x ∈ regularPart P F, samePoint (liftPt x) (D.rep (C.lab x)))
    (hp : p ∈ P \ regularPart P F) : (C.tangents p).card ≤ 6 := by
  apply PencilPoly.six (F := F) (mem_sdiff.mp hp).2
  intro l hl
  obtain ⟨hl,hpl,x,hx,y,hy,ne,he⟩ := mem_filter.mp hl
  obtain ⟨hx,hxl⟩ := mem_onLine.mp hx
  obtain ⟨hy,hyl⟩ := mem_onLine.mp hy
  have hne : p ≠ x := fun e => (mem_sdiff.mp hp).2 (e.symm ▸ hx)
  have h₁ : F.eval (liftPt x) = 0 := (mem_filter.mp (mem_filter.mp hx).1).2
  have h₂ : polar F (liftPt x) (liftPt y) = 0 := by
    obtain ⟨a,_,ha⟩ := hf x hx
    obtain ⟨b,_,hb⟩ := hf y hy
    have he' : polar F (D.rep (C.lab x)) (D.rep (C.lab y)) = 0 :=
      (D.tangent _ _ (fun e => ne (C.inj hx hy e))).mpr ((third_eq_left _ _).mp he).symm
    rw [ha,hb,polar_scale,he',mul_zero]
  have h₃ : polar F (liftPt x) (liftPt p) = 0 := by
    apply polar_line h₁ h₂
    rw [← mem_iff_spans,join_eq hl hxl hyl ne]
    exact hpl
  refine ⟨x,hx,join_eq hl hpl hxl hne,h₁,(mem_filter.mp hx).2,h₃,?_⟩
  apply PencilPoly.no_flex hF h₁ hne h₃ (y := y) (mem_filter.mp (mem_filter.mp hy).1).2 ne.symm
  rw [join_eq hl hxl hpl hne.symm]
  exact hyl

lemma pencil (hF : F.irred) (C : Chords (regularPart P F) G)
    (hc : ∀ x ∈ regularPart P F, samePoint (liftPt x) (D.rep (C.lab x))) :
    ∀ p ∈ P \ regularPart P F, C.Pencil p := by
  intro p hp
  refine ⟨?_,D.bound_polar hF C hc hp⟩
  intro g
  refine ⟨joinPair (p,otherEnd p (D.rep g)),?_⟩
  intro x hx y hy ne hpl he
  have hs := D.complete C hc hx hy ne
  rw [he] at hs
  have hl : joinPair (x,y) ∈ spanned (regularPart P F) := join_mem hx hy ne
  exact (join_eq hl hpl (other_mem hpl hs) (other_ne D g hp)).symm

end GroupChart

theorem real_cubic_facts (groups : RealGroupLaw) : RealCubicFacts := by
  intro F hF P
  obtain ⟨G,inst,⟨D⟩,tors⟩ := groups F hF
  obtain ⟨C,hc⟩ := D.label P
  exact ⟨at_most_one_singular hF P,G,inst,C,tors C.labels,D.pencil hF C hc⟩

/-- The only remaining geometric dependencies of this route to 1.3 are
the intermediate structure result, the real cubic group law and its torsion counts. -/
theorem orchard_from_classical_inputs (s : IntermediateStructure) (groups : RealGroupLaw) : OrchardFrom coarseThreshold :=
  theorem_1_3_of_geometry s (real_cubic_facts groups)

end Orchard
