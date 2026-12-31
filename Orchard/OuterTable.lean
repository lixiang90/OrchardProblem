module

public import Orchard.DepthTable
import Mathlib.Tactic.FinCases

/-!
# Column prices for the two-column margin

Short runs use the outgoing score alone. On runs of length at least 35,
both returns are bounded as soon as two columns remain on each side.
The parameter r is 0 for a population cap of 99 and 1 for 101.
-/
@[expose] public section
namespace Orchard.Outer
open KyOrchard.RealRows.Clip
open Orchard.Depth (left right kind)

def row (a b : ℕ) : ℕ :=
  if b ≥ 28 ∨ (a ≥ 4 ∧ b ≥ 27) ∨ (a ≥ 5 ∧ b ≥ 26) ∨ (a ≥ 9 ∧ b ≥ 25) ∨
      (a ≥ 10 ∧ b ≥ 24) ∨ (a ≥ 11 ∧ b ≥ 22) ∨ (a ≥ 13 ∧ b ≥ 20) ∨
      (a ≥ 14 ∧ b ≥ 19) ∨ (a ≥ 16 ∧ b ≥ 18) ∨ a ≥ 17 then 13 else
  if b ≥ 27 ∨ (a ≥ 2 ∧ b ≥ 26) ∨ (a ≥ 11 ∧ b ≥ 19) then 12 else
  if b ≥ 24 ∨ (a ≥ 7 ∧ b ≥ 21) ∨ (a ≥ 8 ∧ b ≥ 20) ∨ (a ≥ 9 ∧ b ≥ 19) ∨
      (a ≥ 15 ∧ b ≥ 17) then 11 else
  if b ≥ 23 ∨ (a ≥ 3 ∧ b ≥ 21) ∨ (a ≥ 4 ∧ b ≥ 20) ∨ (a ≥ 5 ∧ b ≥ 19) ∨
      (a ≥ 12 ∧ b ≥ 18) ∨ (a ≥ 14 ∧ b ≥ 16) ∨ a ≥ 15 then 10 else
  if (a ≥ 13 ∧ b ≥ 16) ∨ (a ≥ 14 ∧ b ≥ 15) then 8 else
  if a ≥ 1 ∧ b ≥ 22 then 5 else
  if a ≥ 14 then 1 else 0

def score (i j : ℕ) : ℕ := row (min 28 (min i j)) (min 28 (max i j))

theorem score_comm (i j : ℕ) : score i j = score j i := by
  rw [score,score,min_comm i j,max_comm i j]

set_option maxRecDepth 20000
set_option maxHeartbeats 80000000

theorem row_tests :
    ∀ a b : Fin 29, row a b ≤ 13 ∧ row a b ≤ row (a.val+1) b ∧
      row a b ≤ row a (b.val+1) := by decide +kernel

theorem score_le (i j : ℕ) : score i j ≤ 13 :=
  (row_tests ⟨min 28 (min i j),by omega⟩ ⟨min 28 (max i j),by omega⟩).1

theorem score_mono {a b c d : ℕ} (ha : a ≤ c) (hb : b ≤ d) : score a b ≤ score c d := by
  have step {i j k l : ℕ} (h : i ≤ k) (h' : j ≤ l) (hk : k ≤ 28) (hl : l ≤ 28) :
      row i j ≤ row k l := by
    have s : row i j ≤ row k j := by
      induction k, h using Nat.le_induction with
      | base => exact le_rfl
      | succ k _ ih =>
        exact (ih (by omega)).trans (row_tests ⟨k,by omega⟩ ⟨j,by omega⟩).2.1
    induction l, h' using Nat.le_induction with
    | base => exact s
    | succ l _ ih =>
      exact (ih (by omega)).trans (row_tests ⟨k,by omega⟩ ⟨l,by omega⟩).2.2
  unfold score
  apply step <;> omega

/-- Both partners receive the same score. -/
def outgoing (m : ℕ) : ℕ :=
  ((List.range m).map fun i => score i (m-1-i) + score i (m-1-i)).sum

/-- s is the unused allowance, truncated to ten. A cycle of q gives a
second cap when the allowance is small. Interchanging the contacts treats r. -/
def arm (x y : Entry) (k l i j s r : ℕ) : ℕ :=
  let a := left x k i j
  let b := right y l i j
  match x,y with
  | .first,.last =>
    if 41 ≤ i+j+1 ∧ i+j+1+s ≤ 49+r then score (min a (j+s)) (min b (i+s)) else score a b
  | _,_ => score a b

def mix (a b : ℕ) := a + b + 2*max a b

def pair (x y : Entry) (k l i j s r : ℕ) : ℕ :=
  mix (arm x y k l i j s r) (arm y x l k i j s r)

def incoming (x y : Entry) (m k l s r : ℕ) : ℕ :=
  ((List.range (m-4)).map fun a => pair x y k l (a+2) (m-1-(a+2)) s r).sum

theorem full_test : ∀ a : Fin 35, 13 ≤ score a.val (34-a.val) := by decide +kernel

theorem full_score {i j : ℕ} (hm : 35 ≤ i+j+1) :
    score i j = 13 := by
  refine le_antisymm (score_le _ _) ?_
  have h : 13 ≤ score (min i 34) (34-min i 34) := full_test ⟨min i 34,by omega⟩
  exact h.trans (score_mono (by omega) (by omega))

theorem short_test : ∀ m : Fin 35, 2*m.val*39 ≤ 1812 + outgoing m := by
  decide +kernel

/-- Only contacts with the two ends of one string can use the cycle cut. -/
def cyclic : Entry → Entry → Bool
  | .first, .last | .last, .first => true
  | _, _ => false

theorem cyclic_comm (x y : Entry) : cyclic x y = cyclic y x := by
  cases x <;> cases y <;> rfl

def batch (r m : ℕ) : Prop :=
  ∀ b : Fin 28, ∀ t : Fin 11,
    let k := b.val + 2
    let s := t.val
    (m < 41 → s = 0) → k + 3 + s ≤ 100 + 2*r - 2*m → ∀ u v : Fin 3,
    (cyclic (kind u) (kind v) = false → s = 0) →
    78*m + incoming (kind u) (kind v) m k (100+2*r-2*m-k-s) s r ≤
      1812 + 109*r + outgoing m + 52*(m-4)

/- Separate declarations bound the memory needed by kernel reduction.
The last small-cap batch is vacuous, since there is no admissible k. -/
set_option Elab.async false

private theorem b0_35 : batch 0 35 := by unfold batch; decide +kernel
private theorem b0_36 : batch 0 36 := by unfold batch; decide +kernel
private theorem b0_37 : batch 0 37 := by unfold batch; decide +kernel
private theorem b0_38 : batch 0 38 := by unfold batch; decide +kernel
private theorem b0_39 : batch 0 39 := by unfold batch; decide +kernel
private theorem b0_40 : batch 0 40 := by unfold batch; decide +kernel
private theorem b0_41 : batch 0 41 := by unfold batch; decide +kernel
private theorem b0_42 : batch 0 42 := by unfold batch; decide +kernel
private theorem b0_43 : batch 0 43 := by unfold batch; decide +kernel
private theorem b0_44 : batch 0 44 := by unfold batch; decide +kernel
private theorem b0_45 : batch 0 45 := by unfold batch; decide +kernel
private theorem b0_46 : batch 0 46 := by unfold batch; decide +kernel
private theorem b0_47 : batch 0 47 := by unfold batch; decide +kernel
private theorem b0_48 : batch 0 48 := by unfold batch; decide +kernel
private theorem b1_35 : batch 1 35 := by unfold batch; decide +kernel
private theorem b1_36 : batch 1 36 := by unfold batch; decide +kernel
private theorem b1_37 : batch 1 37 := by unfold batch; decide +kernel
private theorem b1_38 : batch 1 38 := by unfold batch; decide +kernel
private theorem b1_39 : batch 1 39 := by unfold batch; decide +kernel
private theorem b1_40 : batch 1 40 := by unfold batch; decide +kernel
private theorem b1_41 : batch 1 41 := by unfold batch; decide +kernel
private theorem b1_42 : batch 1 42 := by unfold batch; decide +kernel
private theorem b1_43 : batch 1 43 := by unfold batch; decide +kernel
private theorem b1_44 : batch 1 44 := by unfold batch; decide +kernel
private theorem b1_45 : batch 1 45 := by unfold batch; decide +kernel
private theorem b1_46 : batch 1 46 := by unfold batch; decide +kernel
private theorem b1_47 : batch 1 47 := by unfold batch; decide +kernel
private theorem b1_48 : batch 1 48 := by unfold batch; decide +kernel

theorem cases_test : ∀ z : Fin 2, ∀ a : Fin 14, batch z.val (a.val+35) := by
  intro z a
  fin_cases z <;> fin_cases a
  · exact b0_35
  · exact b0_36
  · exact b0_37
  · exact b0_38
  · exact b0_39
  · exact b0_40
  · exact b0_41
  · exact b0_42
  · exact b0_43
  · exact b0_44
  · exact b0_45
  · exact b0_46
  · exact b0_47
  · exact b0_48
  · exact b1_35
  · exact b1_36
  · exact b1_37
  · exact b1_38
  · exact b1_39
  · exact b1_40
  · exact b1_41
  · exact b1_42
  · exact b1_43
  · exact b1_44
  · exact b1_45
  · exact b1_46
  · exact b1_47
  · exact b1_48

theorem long_test (x y : Entry) {m k s r : ℕ} (hr : r ≤ 1) (hm : 35 ≤ m)
    (hu : m ≤ 48) (hk : 2 ≤ k) (ht : s ≤ 10) (hz : m < 41 → s = 0)
    (hc : cyclic x y = false → s = 0) (hs : k+3+s ≤ 100+2*r-2*m) :
    78*m + incoming x y m k (100+2*r-2*m-k-s) s r ≤
      1812 + 109*r + outgoing m + 52*(m-4) := by
  have cover (z : Entry) : ∃ u : Fin 3, kind u = z := by
    cases z
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  obtain ⟨u,rfl⟩ := cover x
  obtain ⟨v,rfl⟩ := cover y
  have h := cases_test ⟨r,by omega⟩ ⟨m-35,by omega⟩
  unfold batch at h
  specialize h ⟨k-2,by omega⟩ ⟨s,by omega⟩
  simp only [Nat.sub_add_cancel hm,Nat.sub_add_cancel hk] at h
  exact h hz hs u v hc

end Orchard.Outer
