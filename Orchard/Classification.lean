module

public import Orchard.Tangents
public import Orchard.Consequences

/-! Only an embedding into the product of a real line, a circle and a
two-element group is required from the real group classification in §2. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Orchard

/-- Coordinates for ℝ × (ℝ/ℤ) × ℤ/2. The phase is represented in [0,1).
Unused coordinates are zero. The two cases of phase addition encode the
possible carry when adding two representatives. -/
structure Coordinates (G : Type) [AddCommGroup G] where
  realPart : G → ℝ
  phase : G → ℝ
  bit : G → Bool
  ext : ∀ {a b}, realPart a = realPart b → phase a = phase b → bit a = bit b → a = b
  real_add : ∀ a b, realPart (a+b) = realPart a + realPart b
  phase_zero : phase 0 = 0
  phase_mem : ∀ a, 0 ≤ phase a ∧ phase a < 1
  phase_add : ∀ a b, phase (a+b) = phase a + phase b ∨ phase (a+b) + 1 = phase a + phase b
  bit_add : ∀ a b, bit (a+b) = xor (bit a) (bit b)

namespace Coordinates
variable {G : Type} [AddCommGroup G] (D : Coordinates G)
include D

lemma two (A : Finset G) (t : G) : (A.filter fun x => third x x = t).card ≤ 4 := by
  let S := A.filter fun x => third x x = t
  let code := fun x => (D.bit x, decide (D.phase (-t) = D.phase x + D.phase x))
  have he : ∀ x ∈ S, x+x = -t := by
    intro x hx
    rw [← (mem_filter.mp hx).2]
    unfold third
    abel
  have hi : Set.InjOn code S := by
    intro x hx y hy hc
    have hr := D.real_add x x
    have hr' := D.real_add y y
    have hp := D.phase_add x x
    have hp' := D.phase_add y y
    rw [he x hx] at hr hp
    rw [he y hy] at hr' hp'
    simp only [code,Prod.mk.injEq,decide_eq_decide] at hc
    refine D.ext (by linarith) ?_ hc.1
    by_cases h : D.phase (-t) = D.phase x + D.phase x
    · linarith [hc.2.mp h]
    · linarith [hp.resolve_left h,hp'.resolve_left (mt hc.2.mpr h)]
  have h : S.card ≤ (univ : Finset (Bool × Bool)).card :=
    card_le_card_of_injOn code (fun _ _ => mem_univ _) hi
  exact h.trans (by decide)

lemma three (A : Finset G) : (flex A).card ≤ 3 := by
  let S := ({(0 : ℝ),1,2} : Finset ℝ)
  have h : ∀ x ∈ flex A, D.realPart x = 0 ∧ (3 * D.phase x) ∈ S ∧ D.bit x = D.bit 0 := by
    intro x hx
    have e : third x x = x := (mem_filter.mp hx).2
    have ex : x+x+x = 0 := by
      calc
        _ = (x+x) + third x x := by rw [e]
        _ = 0 := by unfold third; abel
    have hr := D.real_add (x+x) x
    have hz := D.real_add 0 0
    rw [zero_add] at hz
    rw [ex, D.real_add] at hr
    have hp := D.phase_add (x+x) x
    rw [ex,D.phase_zero] at hp
    refine ⟨by linarith,?_,?_⟩
    · simp only [S,mem_insert,mem_singleton]
      rcases D.phase_add x x with he|he <;> rcases hp with hp|hp
      · left; linarith
      · right; left; linarith
      · right; left; linarith
      · right; right; linarith
    · have hb := D.bit_add (x+x) x
      rw [ex,D.bit_add] at hb
      rw [hb]
      cases D.bit x <;> rfl
  have hi : Set.InjOn (fun x => 3 * D.phase x) (flex A) := by
    intro x hx y hy he
    obtain ⟨hx,_,hb⟩ := h x hx
    obtain ⟨hy,_,hb'⟩ := h y hy
    exact D.ext (hx.trans hy.symm) (by dsimp at he; linarith) (hb.trans hb'.symm)
  exact (card_le_card_of_injOn _ (t := S) (fun x hx => (h x hx).2.1) hi).trans
    (by simp [S])

theorem torsion (A : Finset G) : TorsionBounds A := ⟨D.two A,D.three A⟩
end Coordinates

/-- The real group law and the embedding implied by the four cases of
Green–Tao Theorem 2.5. Independent of the finite configuration. -/
def CubicClassification : Prop :=
  ∀ F : CubicForm, F.irred → ∃ (G : Type) (_ : AddCommGroup G),
    Nonempty (GroupChart F G) ∧ Nonempty (Coordinates G)

theorem group_law (h : CubicClassification) : RealGroupLaw := by
  intro F hF
  obtain ⟨G,inst,hD,⟨c⟩⟩ := h F hF
  exact ⟨G,inst,hD,c.torsion⟩

/-- The numerical orchard result using only two named external hypotheses. -/
theorem orchard_via_classification (intermediate : IntermediateStructure) (groups : CubicClassification) :
    OrchardFrom coarseThreshold :=
  orchard_from_classical_inputs intermediate (group_law groups)

theorem orchard_max_via_classification (intermediate : IntermediateStructure) (groups : CubicClassification)
    (n : ℕ) (hn : coarseThreshold ≤ n) :
    IsGreatest {t | ∃ P : Finset Point, P.card = n ∧ N P 3 = t} (orchardNumber n) :=
  exact_maximum intermediate (real_cubic_facts (group_law groups)) n hn

end Orchard
