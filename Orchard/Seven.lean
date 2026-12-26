module

public import Orchard.Threshold
public import Orchard.CubicParam
public import Mathlib.Tactic.FinCases

/-! Seven points disprove a cutoff of seven or less. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Orchard
namespace Seven

def points : Finset Point := {(0,0),(6,0),(0,6),(3,0),(0,3),(3,3),(2,2)}

def endpoints : Fin 6 → Point × Point
  | 0 => ((0,0),(6,0))
  | 1 => ((0,0),(0,6))
  | 2 => ((6,0),(0,6))
  | 3 => ((0,0),(3,3))
  | 4 => ((6,0),(0,3))
  | 5 => ((0,6),(3,0))

def row (i : Fin 6) := joinPair (endpoints i)

lemma size : points.card = 7 := by
  norm_num [points,card_insert_of_notMem,Prod.mk.injEq]

lemma distinct (i : Fin 6) : (endpoints i).1 ≠ (endpoints i).2 := by
  fin_cases i <;> norm_num [endpoints]

lemma mem_row (i : Fin 6) (p : Point) :
    p ∈ row i ↔ area (endpoints i).1 (endpoints i).2 p = 0 :=
  mem_iff_area (distinct i)

set_option maxHeartbeats 1000000 in
lemma rows (i : Fin 6) : row i ∈ rich points 3 := by
  refine mem_rich.mpr ⟨join_mem (a := (endpoints i).1) (b := (endpoints i).2)
    ?_ ?_ (distinct i),?_⟩
  · fin_cases i <;> norm_num [points,endpoints]
  · fin_cases i <;> norm_num [points,endpoints]
  · fin_cases i <;> norm_num [onLine,points,filter_insert,filter_singleton,mem_row,endpoints,
      area,card_insert_of_notMem,Prod.mk.injEq]

set_option maxHeartbeats 1000000 in
lemma different : Function.Injective row := by
  intro i j he
  have h₁ : (endpoints i).1 ∈ row j := he ▸
    (show (endpoints i).1 ∈ row i from left_mem_affineSpan_pair _ _ _)
  have h₂ : (endpoints i).2 ∈ row j := he ▸
    (show (endpoints i).2 ∈ row i from right_mem_affineSpan_pair _ _ _)
  rw [mem_row] at h₁ h₂
  revert h₁ h₂
  fin_cases i <;> fin_cases j <;> norm_num [area,endpoints]

theorem counterexample : 6 ≤ N points 3 := by
  have h := card_le_card_of_injOn row (s := univ) (t := rich points 3)
    (fun i _ => rows i) different.injOn
  rwa [card_univ,Fintype.card_fin] at h

end Seven

theorem cutoff_lower {k : ℕ} (h : OrchardFrom k) : 8 ≤ k := by
  by_contra! hk
  have ht := h Seven.points (by rw [Seven.size]; omega)
  rw [Seven.size, show orchardNumber 7 = 5 by decide] at ht
  exact (by decide : ¬ 6 ≤ 5) (Seven.counterexample.trans ht)

end Orchard
