module

public import Orchard.Extremal

/-! Corrected shifted-coset counts for Proposition 2.6 of v3, pp. 18–19. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Orchard
variable {P : Finset Point}

/-- A closed coset attains the bound precisely when it contains a flex,
equivalently when its ordinary-line count is strictly below its size. -/
theorem coset_equality (h : CosetModel P) (hn : 3 ≤ P.card) :
    N P 3 = orchardNumber P.card ↔ N P 2 < P.card := by
  obtain ⟨_,_,G,inst,D,C,H,g,_,hg,_,hl⟩ := h
  have hc : ∀ x ∈ C.labels, ∀ y ∈ C.labels, third x y ∈ C.labels := by
    intro x hx y hy
    rw [hl]
    have e : third x y - g = -((x-g) + (y-g) + (g+g+g)) := by unfold third; abel
    rw [e]
    exact H.neg_mem (H.add_mem (H.add_mem ((hl _).mp hx) ((hl _).mp hy)) hg)
  obtain ⟨h₂,h₃⟩ := C.closed_counts hc
  constructor
  · intro he
    have := floor_lower hn he.ge
    omega
  · intro he
    exact (C.closed_sharp hc (by omega) (D.three_bound _) hn).1

theorem extremal_iff_of_inputs (s : IntermediateStructure) (groups : CubicLaw) (hn : coarseThreshold ≤ P.card) :
    N P 3 = orchardNumber P.card ↔ CosetModel P ∧ N P 2 < P.card := by
  have h := (show 3 ≤ coarseThreshold by decide).trans hn
  constructor
  · intro ht
    have hc := extremal_coset_of_inputs s groups hn ht.ge
    exact ⟨hc,(coset_equality hc h).mp ht⟩
  · rintro ⟨hc,he⟩
    exact (coset_equality hc h).mpr he

namespace Param

private lemma subset_labels {G : Type} [AddCommGroup G] {A : Finset Point}
    (C : Chords A G) (B : Finset G) (hC : B ⊆ C.labels) :
    ∃ P : Finset Point, ∃ C : Chords P G, C.labels = B := by
  let P := A.filter fun x => C.lab x ∈ B
  have hs : P ⊆ A := filter_subset _ _
  let D : Chords P G :=
    ⟨C.lab,C.inj.mono hs,fun x hx y hy z hz => C.chord _ (hs hx) _ (hs hy) _ (hs hz)⟩
  refine ⟨P,D,?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hx).2
  · intro hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hC hi)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hi⟩,rfl⟩

lemma subset_cyclic {n : ℕ} [NeZero n] (B : Finset (ZMod n)) :
    ∃ P : Finset Point, ∃ C : Chords P (ZMod n), C.labels = B := by
  obtain ⟨A,C,_,hC⟩ := cyclic n
  exact subset_labels C B (by rw [hC]; exact subset_univ _)

/-- The labels are 1 + {0,3,6} mod 9. The three real points span three
ordinary lines, whereas the printed n - 1 formula would give two. -/
theorem shift_nine :
    ∃ P : Finset Point, ∃ C : Chords P (ZMod 9), C.labels = {1,4,7} ∧
      P.card = 3 ∧ N P 2 = 3 ∧ N P 3 = 0 := by
  obtain ⟨P,C,hc⟩ := subset_cyclic ({1,4,7} : Finset (ZMod 9))
  have h : P.card = 3 := by rw [← C.size,hc]; decide
  have hf : flex C.labels = ∅ := by
    rw [hc]
    ext x
    simp only [flex,mem_filter,mem_insert,mem_singleton,notMem_empty,iff_false]
    rintro ⟨rfl|rfl|rfl,he⟩ <;> exact (by decide : ¬ _) he
  have hl : ∀ x ∈ C.labels, ∀ y ∈ C.labels, third x y ∈ C.labels := by
    rw [hc]
    simp only [mem_insert,mem_singleton]
    rintro x (rfl|rfl|rfl) y (rfl|rfl|rfl) <;> decide
  obtain ⟨h₂,h₃⟩ := C.closed_counts hl
  rw [h,hf,card_empty] at h₂ h₃
  exact ⟨P,C,hc,h,by omega,by omega⟩

/-- The labels are 4 + {0,3,6,9} mod 12. Here the translated set attains
the full orchard bound of one triple line. -/
theorem shift_twelve :
    ∃ P : Finset Point, ∃ C : Chords P (ZMod 12), C.labels = {1,4,7,10} ∧
      P.card = 4 ∧ N P 2 = 3 ∧ N P 3 = 1 := by
  obtain ⟨P,C,hc⟩ := subset_cyclic ({1,4,7,10} : Finset (ZMod 12))
  have h : P.card = 4 := by rw [← C.size,hc]; decide
  have hf : flex C.labels = {4} := by
    rw [hc]
    ext x
    simp only [flex,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨rfl|rfl|rfl|rfl,he⟩ <;> first | rfl | exact False.elim ((by decide : ¬ _) he)
    · rintro rfl
      decide
  have hl : ∀ x ∈ C.labels, ∀ y ∈ C.labels, third x y ∈ C.labels := by
    rw [hc]
    simp only [mem_insert,mem_singleton]
    rintro x (rfl|rfl|rfl|rfl) y (rfl|rfl|rfl|rfl) <;> decide
  obtain ⟨h₂,h₃⟩ := C.closed_counts hl
  rw [h,hf,card_singleton] at h₂ h₃
  exact ⟨P,C,hc,h,by omega,by omega⟩

end Param
end Orchard
