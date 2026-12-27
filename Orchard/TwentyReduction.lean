module

public import Orchard.Pivot
public import Orchard.Realize
public import Orchard.Catalogue

/-! Separate the geometric reduction and the validation of the exported
tables from the still open finite coverage step. -/
@[expose] public section
noncomputable section
namespace Orchard.Gaps
open Finset
open scoped Classical

def Branch (P : Finset Point) : Prop :=
  (∃ l ∈ cleanEdges P,
    let Q := off P l
    ∃ X Y, Frame Q X Y ∧ Paired X Q ∧ Paired Y Q ∧
      PathFor Q X Y 9 ∧ PathFor Q X (fun a => -Y a) 9 ∧
      Budgets (N P 2) (N P 3) (N P 4) (sector Q X Y) (sector Q X (fun a => -Y a)) P) ∨
  (cleanEdges P = ∅ ∧ N P 2 = 16 ∧ ∃ q l, Centre P q ∧ l ∈ linesAt P 2 q ∧
    ShortPaths P q l ∧ ∀ E ⊆ rich P 2, (∀ k ∈ E, q ∉ k) →
      (repeated P E).card + (isolated P E).card ≤ 5)

theorem catalogue_unrealizable (P : Finset Point) :
    ∀ v ∈ Cert.catalogue.data, ¬ Cert.Fits P v :=
  fun _ h => Cert.packet_unrealizable Cert.catalogue h

/-- Any counterexample would have to escape the entire exported list.
The converse coverage statement is not assumed. -/
theorem twenty_unlisted {P : Finset Point} (hn : P.card = 20) (ht : 57 < N P 3) :
    (∀ l ∈ spanned P, (onLine P l).card ≤ 4) ∧
    (N P 2, N P 3, N P 4) ∈ ({(16,58,0),(13,59,0),(10,58,1)} :
      Finset (ℕ × ℕ × ℕ)) ∧ Branch P ∧
    ∀ v ∈ Cert.catalogue.data, ¬ Cert.Fits P v := by
  have h : orchardNumber P.card < N P 3 := by
    rw [hn,show orchardNumber 20 = 57 by decide]
    exact ht
  obtain ⟨hu,hv⟩ := twenty_refined hn h
  refine ⟨hu,hv,?_,catalogue_unrealizable P⟩
  rcases eq_empty_or_nonempty (cleanEdges P) with e|⟨l,hl⟩
  · exact Or.inr ⟨e,short_paths hn h e⟩
  exact Or.inl ⟨l,hl,clean_paths hn h hl⟩

end Orchard.Gaps
