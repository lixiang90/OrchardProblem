import Orchard.Range

/- Independent type check of the final statement. Only standard types and
operations appear in the bound, including the count of distinct affine lines. -/
open Finset
open scoped Classical

noncomputable section

theorem orchard_expanded (P : Finset (ℝ × ℝ)) (h : 1825 ≤ P.card) :
    ((P.offDiag.image fun ab => line[ℝ, ab.1, ab.2]).filter fun l =>
      (P.filter fun p => p ∈ l).card = 3).card ≤
      ⌊(P.card : ℝ) * ((P.card : ℝ) - 3) / 6⌋₊ + 1 :=
  Orchard.theorem_1_3 P h

theorem orchard_sharp_expanded (n : ℕ) (h : 1825 ≤ n) :
    IsGreatest { t : ℕ | ∃ P : Finset (ℝ × ℝ), P.card = n ∧
      ((P.offDiag.image fun ab => line[ℝ, ab.1, ab.2]).filter fun l =>
        (P.filter fun p => p ∈ l).card = 3).card = t }
      (⌊(n : ℝ) * ((n : ℝ) - 3) / 6⌋₊ + 1) :=
  Orchard.orchard_exact n h

theorem twenty_upper_expanded (P : Finset (ℝ × ℝ)) (h : P.card = 20) :
    ((P.offDiag.image fun ab => line[ℝ, ab.1, ab.2]).filter fun l =>
      (P.filter fun p => p ∈ l).card = 3).card ≤ 59 :=
  Orchard.twenty_upper h

#check twenty_upper_expanded
#print axioms twenty_upper_expanded

theorem cubic_twenty_expanded (P : Finset (ℝ × ℝ)) (h : 20 ≤ P.card)
    (F : Orchard.CubicForm) (hF : ∀ p ∈ P, F.eval (p.1,p.2,1) = 0) :
    ((P.offDiag.image fun ab => line[ℝ, ab.1, ab.2]).filter fun l =>
      (P.filter fun p => p ∈ l).card = 3).card ≤
      ⌊(P.card : ℝ) * ((P.card : ℝ) - 3) / 6⌋₊ + 1 := by
  rw [← Orchard.floor_real _ (by omega)]
  exact Orchard.all_cubics F (filter_true_of_mem hF) h

#check cubic_twenty_expanded
#print axioms cubic_twenty_expanded

theorem nineteen_expanded :
    ∃ P : Finset (ℝ × ℝ), P.card = 19 ∧
      52 ≤ ((P.offDiag.image fun ab => line[ℝ, ab.1, ab.2]).filter fun l =>
        (P.filter fun p => p ∈ l).card = 3).card :=
  Orchard.Cert.witness19

theorem sixteen_maximum_expanded :
    IsGreatest { t : ℕ | ∃ P : Finset (ℝ × ℝ), P.card = 16 ∧
      ((P.offDiag.image fun ab => line[ℝ, ab.1, ab.2]).filter fun l =>
        (P.filter fun p => p ∈ l).card = 3).card = t } 37 :=
  Orchard.sixteen_exact

#check nineteen_expanded
#check sixteen_maximum_expanded
#print axioms nineteen_expanded
#print axioms sixteen_maximum_expanded
#check orchard_expanded
#check orchard_sharp_expanded
#print axioms orchard_expanded
#print axioms orchard_sharp_expanded
end
