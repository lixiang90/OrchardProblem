module

public import Orchard.DepthTable

/-!
# A four-valued column score including endpoints

The gap bounds and the cycle cut are unchanged. An endpoint scores three
when there are at least 26 further columns. The inner sum starts at depth
three. A possible collision at depth three receives the full return.
-/
@[expose] public section
namespace Orchard.Edge
open KyOrchard.RealRows.Clip
open Orchard.Depth (left right kind)

def row (a b : ℕ) : ℕ :=
  if b ≥ 26 ∨ a ≥ 18 ∨ (a ≥ 5 ∧ b ≥ 25) ∨ (a ≥ 6 ∧ b ≥ 24) ∨
    (a ≥ 10 ∧ b ≥ 23) ∨ (a ≥ 11 ∧ b ≥ 22) ∨ (a ≥ 13 ∧ b ≥ 20) ∨
    (a ≥ 15 ∧ b ≥ 19) ∨ (a ≥ 17 ∧ b ≥ 18) then 3 else
  if b ≥ 24 ∨ (a ≥ 1 ∧ b ≥ 23) ∨ (a ≥ 2 ∧ b ≥ 22) ∨ (a ≥ 10 ∧ b ≥ 20) ∨
    (a ≥ 11 ∧ b ≥ 19) then 2 else
  if a ≥ 14 ∨ (a ≥ 5 ∧ b ≥ 21) ∨ (a ≥ 6 ∧ b ≥ 20) ∨ (a ≥ 8 ∧ b ≥ 19) ∨
    (a ≥ 10 ∧ b ≥ 18) ∨ (a ≥ 12 ∧ b ≥ 17) ∨ (a ≥ 13 ∧ b ≥ 16) then 1 else 0

def score (i j : ℕ) : ℕ := row (min 26 (min i j)) (min 26 (max i j))

theorem score_comm (i j : ℕ) : score i j = score j i := by
  rw [score,score,min_comm i j,max_comm i j]

set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

theorem row_tests :
    ∀ a b : Fin 27, row a b ≤ 3 ∧ row a b ≤ row (a.val+1) b ∧
      row a b ≤ row a (b.val+1) := by decide +kernel

theorem score_le (i j : ℕ) : score i j ≤ 3 :=
  (row_tests ⟨min 26 (min i j),by omega⟩ ⟨min 26 (max i j),by omega⟩).1

theorem score_mono {a b c d : ℕ} (ha : a ≤ c) (hb : b ≤ d) : score a b ≤ score c d := by
  have step {i j k l : ℕ} (h : i ≤ k) (h' : j ≤ l) (hk : k ≤ 26) (hl : l ≤ 26) :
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

/-- s is the unused allowance, truncated to seven. A cycle of q gives a
second cap when the allowance is small. Interchanging the contacts treats r. -/
def arm (x y : Entry) (k l i j s : ℕ) : ℕ :=
  let a := left x k i j
  let b := right y l i j
  match x,y with
  | .first,.last =>
    if 44 ≤ i+j+1 ∧ i+j+1+s ≤ 50 then score (min a (j+s)) (min b (i+s)) else score a b
  | _,_ => score a b

def mix (a b : ℕ) := a + b + 2*max a b

/-- If the first partner can lie exactly two steps from the pivot,
we leave the corresponding return at depth three unrestricted. -/
def cap (x y : Entry) (k l i j s : ℕ) : ℕ :=
  if (k = 2 ∧ j = 3) ∨ (l = 2 ∧ i = 3) then 3 else arm x y k l i j s

def pair (x y : Entry) (k l i j s : ℕ) : ℕ :=
  mix (cap x y k l i j s) (cap y x l k i j s)

def incoming (x y : Entry) (m k l s : ℕ) : ℕ :=
  ((List.range (m-6)).map fun a => pair x y k l (a+3) (m-1-(a+3)) s).sum

theorem full_score {i j : ℕ} (hm : 37 ≤ i+j+1) :
    score i j = 3 := by
  have hu := score_le i j
  unfold score row at *
  split_ifs <;> omega

theorem short_test : ∀ m : Fin 37, 2*m.val*9 ≤ 436 + outgoing m := by
  decide +kernel

theorem cases_test : ∀ a : Fin 12, ∀ b : Fin 24, ∀ t : Fin 8,
    let m := a.val + 37
    let k := b.val + 2
    let s := t.val
    (m < 44 → s = 0) → k + 3 + s ≤ 102 - 2*m → ∀ u v : Fin 3,
    18*m + incoming (kind u) (kind v) m k (102-2*m-k-s) s ≤
      436 + outgoing m + 12*(m-6) := by
  decide +kernel

theorem long_test (x y : Entry) {m k s : ℕ} (hm : 37 ≤ m) (hu : m ≤ 48) (hk : 2 ≤ k)
    (ht : s ≤ 7) (hz : m < 44 → s = 0) (hs : k+3+s ≤ 102-2*m) :
    18*m + incoming x y m k (102-2*m-k-s) s ≤ 436 + outgoing m + 12*(m-6) := by
  have cover (z : Entry) : ∃ u : Fin 3, kind u = z := by
    cases z
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  obtain ⟨u,rfl⟩ := cover x
  obtain ⟨v,rfl⟩ := cover y
  have h := cases_test ⟨m-37,by omega⟩ ⟨k-2,by omega⟩ ⟨s,by omega⟩
  simp only [Nat.sub_add_cancel hm,Nat.sub_add_cancel hk] at h
  exact h hz hs u v

end Orchard.Edge
