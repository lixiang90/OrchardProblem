import Orchard.Complete

/- Independent type check of the final statement. Only standard types and
operations appear in the bound, including the count of distinct affine lines. -/
open Finset
open scoped Classical

noncomputable section

theorem orchard_expanded (P : Finset (ℝ × ℝ)) (h : 2^134 ≤ P.card) :
    ((P.offDiag.image fun ab => line[ℝ, ab.1, ab.2]).filter fun l =>
      (P.filter fun p => p ∈ l).card = 3).card ≤
      ⌊(P.card : ℝ) * ((P.card : ℝ) - 3) / 6⌋₊ + 1 :=
  Orchard.theorem_1_3 P h

theorem orchard_sharp_expanded (n : ℕ) (h : 2^134 ≤ n) :
    IsGreatest { t : ℕ | ∃ P : Finset (ℝ × ℝ), P.card = n ∧
      ((P.offDiag.image fun ab => line[ℝ, ab.1, ab.2]).filter fun l =>
        (P.filter fun p => p ∈ l).card = 3).card = t }
      (⌊(n : ℝ) * ((n : ℝ) - 3) / 6⌋₊ + 1) :=
  Orchard.orchard_exact n h

#check orchard_expanded
#check orchard_sharp_expanded
#print axioms orchard_expanded
#print axioms orchard_sharp_expanded
end
