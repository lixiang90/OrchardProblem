module

public import Orchard.Sector

/-! Completeness of two pruning rules for the reversal search.
Retain the line set and both labelled endpoint permutations exactly. -/
@[expose] public section
noncomputable section
namespace Orchard.Gaps
open Finset
open scoped Classical
variable {Q : Finset Point} {X Y : Point → ℝ}
  {L R A B C : List Point} {T : Finset Flat} {l : Flat} {prev goal : ℕ}

/-- A search path. The next block must reach at least the previous start,
and the remaining score budget must still allow the desired terminal score.
All positions are zero based and right endpoints are exclusive. -/
inductive SearchPath (Q : Finset Point) (X : Point → ℝ) (goal : ℕ) :
    ℕ → Finset Flat → List Point → List Point → Prop where
  | done {R : List Point} {prev : ℕ} (h : goal ≤ score X R) : SearchPath Q X goal prev ∅ R R
  | step {prev : ℕ} {T : Finset Flat} {l : Flat} {A B C R : List Point}
      (hl : l ∈ T) (he : B.toFinset = onLine Q l)
      (hlen : B.length = (onLine Q l).card)
      (h₂ : 2 ≤ B.length) (h₄ : B.length ≤ 4)
      (hi : B.Pairwise fun a b => X a < X b)
      (pos : prev < A.length + B.length)
      (budget : goal ≤ score X (A ++ B ++ C) + ∑ m ∈ T, cost (onLine Q m).card)
      (tail : SearchPath Q X goal A.length (T.erase l) (A ++ B.reverse ++ C) R) :
      SearchPath Q X goal prev T (A ++ B ++ C) R

lemma SearchPath.trace (w : SearchPath Q X goal prev T L R) :
    Trace Q X T L R ∧ goal ≤ score X R := by
  induction w with
  | done h => exact ⟨.done _,h⟩
  | step hl he hlen h₂ h₄ hi _ _ _ ih => exact ⟨.step hl he hlen h₂ h₄ hi ih.1,ih.2⟩

private def First (Q : Finset Point) (X : Point → ℝ) (T : Finset Flat)
    (L R : List Point) (i j : ℕ) : Prop :=
  ∃ (l : Flat) (A B C : List Point), L = A ++ B ++ C ∧
    i = A.length ∧ j = A.length + B.length ∧
    l ∈ T ∧ B.toFinset = onLine Q l ∧ B.length = (onLine Q l).card ∧
    2 ≤ B.length ∧ B.length ≤ 4 ∧ (B.Pairwise fun a b => X a < X b) ∧
    Trace Q X (T.erase l) (A ++ B.reverse ++ C) R

private lemma split_prefix {D E : List Point} (e : A ++ B = D ++ E)
    (h : D.length ≤ A.length) : ∃ M, A = D ++ M ∧ E = M ++ B := by
  rcases List.append_eq_append_iff.mp e with ⟨M,rfl,eq⟩|h
  · rw [List.length_append] at h
    have : M = [] := List.length_eq_zero_iff.mp (by omega)
    subst M
    exact ⟨[],by simp,by simpa using eq.symm⟩
  exact h

/-- A consecutive pair of disjoint blocks can be interchanged. -/
private lemma swap_left (hl : l ∈ T) (he : B.toFinset = onLine Q l)
    (hlen : B.length = (onLine Q l).card) (h₂ : 2 ≤ B.length) (h₄ : B.length ≤ 4)
    (hi : B.Pairwise fun a b => X a < X b) {i j : ℕ}
    (first : First Q X (T.erase l) (A ++ B.reverse ++ C) R i j)
    (left : j ≤ A.length) : ∃ k, First Q X T (A ++ B ++ C) R i k := by
  obtain ⟨m,D,E,F,eq,rfl,rfl,hm,em,hm',e₂,e₄,ei,tail⟩ := first
  rw [List.append_assoc] at eq
  obtain ⟨M,rfl,rfl⟩ := split_prefix eq (by rw [List.length_append]; exact left)
  have ⟨ne,hm⟩ := mem_erase.mp hm
  refine ⟨_,m,D,E,M ++ (B ++ C),by simp only [List.append_assoc],rfl,rfl,
    hm,em,hm',e₂,e₄,ei,?_⟩
  rw [← List.append_assoc,← List.append_assoc]
  refine .step (mem_erase.mpr ⟨ne.symm,hl⟩) he hlen h₂ h₄ hi ?_
  rw [Finset.erase_right_comm] at tail
  simpa only [List.append_assoc] using tail

private theorem normalize (w : Trace Q X T L R) (hr : goal ≤ score X R)
    (prior : ∀ i j, First Q X T L R i j → prev < j) :
    SearchPath Q X goal prev T L R := by
  induction T using Finset.strongInductionOn generalizing L prev with
  | _ T ih =>
  by_cases hn : T.Nonempty
  · have ex : ∃ i j, First Q X T L R i j := by
      cases w with
      | done => simp at hn
      | @step _ l A B C _ hl he hlen h₂ h₄ hi tail =>
        exact ⟨_,_,l,A,B,C,rfl,rfl,rfl,hl,he,hlen,h₂,h₄,hi,tail⟩
    obtain ⟨j,hj⟩ := Nat.find_spec ex
    have pos := prior _ _ hj
    obtain ⟨l,A,B,C,rfl,hA,rfl,hl,he,hlen,h₂,h₄,hi,tail⟩ := hj
    refine .step hl he hlen h₂ h₄ hi pos (hr.trans w.bound)
      (ih (T.erase l) (erase_ssubset hl) tail ?_)
    intro i j hf
    by_contra! h
    obtain ⟨k,hk⟩ := swap_left hl he hlen h₂ h₄ hi hf h
    have hm := Nat.find_min' ex (show ∃ j, First Q X T (A ++ B ++ C) R i j from ⟨k,hk⟩)
    obtain ⟨_,D,E,_,_,hd,he,_,_,_,he',_⟩ := hf
    omega
  cases w with
  | done => exact .done hr
  | step hl => exact (hn ⟨_,hl⟩).elim

theorem trace_iff_search : SearchPath Q X goal 0 T L R ↔ Trace Q X T L R ∧ goal ≤ score X R := by
  refine ⟨SearchPath.trace,fun ⟨w,hr⟩ => normalize w hr ?_⟩
  rintro i j ⟨_,_,_,_,_,_,rfl,_,_,_,h₂,_⟩
  omega

end Orchard.Gaps
