module

public import KyOrchard.ClipAccount

/-!
# An integer score depending on both distances to the ends of a strip

A column has zero-based distances i and j. Each score lies between 0 and
12. The table is a certificate: the verification below uses only natural
numbers and kernel reduction. No optimality property is used.
-/
@[expose] public section
namespace Orchard.Depth
open KyOrchard.RealRows.Clip

/-- The two inputs are sorted, then truncated to 24. -/
def row (a b : ℕ) : ℕ :=
  if a = 0 then 0 else
  if b ≥ 24 ∨ a ≥ 18 ∨ (a ≥ 17 ∧ b ≥ 19) ∨ (a ≥ 14 ∧ b ≥ 20) ∨
    (a ≥ 12 ∧ b ≥ 21) ∨ (a ≥ 10 ∧ b ≥ 23) then 12 else
  if (a ≥ 17 ∧ b ≥ 18) ∨ (a ≥ 10 ∧ b ≥ 20) then 9 else
  if a ≥ 6 ∧ b ≥ 23 then 7 else
  if (a ≥ 6 ∧ b ≥ 22) ∨ (a ≥ 8 ∧ b ≥ 20) ∨ (a ≥ 15 ∧ b ≥ 19) ∨
    (a ≥ 16 ∧ b ≥ 18) then 1 else 0

def score (i j : ℕ) : ℕ := row (min 24 (min i j)) (min 24 (max i j))

theorem score_comm (i j : ℕ) : score i j = score j i := by
  rw [score,score,min_comm i j,max_comm i j]

@[simp] theorem zero_score (j : ℕ) : score 0 j = 0 := by simp [score,row]
@[simp] theorem score_zero (i : ℕ) : score i 0 = 0 := by rw [score_comm,zero_score]

set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

theorem row_tests :
    ∀ a b : Fin 25, row a b ≤ 12 ∧ row a b ≤ row (a.val+1) b ∧
      row a b ≤ row a (b.val+1) := by decide +kernel

theorem score_le (i j : ℕ) : score i j ≤ 12 :=
  (row_tests ⟨min 24 (min i j),by omega⟩ ⟨min 24 (max i j),by omega⟩).1

theorem score_mono {a b c d : ℕ} (ha : a ≤ c) (hb : b ≤ d) : score a b ≤ score c d := by
  have step {i j k l : ℕ} (h : i ≤ k) (h' : j ≤ l) (hk : k ≤ 24) (hl : l ≤ 24) :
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

/-- Two partners per column. Endpoints have score zero. -/
def outgoing (m : ℕ) : ℕ :=
  ((List.range m).map fun i => score i (m-1-i) + score i (m-1-i)).sum

/-- Upper bounds for the two returns in the direction of a gap. -/
def left (x : Entry) (k i j : ℕ) : ℕ :=
  match x with
  | .first => k+i-2
  | .last => (k+j-1)/2
  | .outside => k-1

def right (x : Entry) (k i j : ℕ) : ℕ :=
  match x with
  | .first => (k+i-1)/2
  | .last => k+j-2
  | .outside => k-1

/-- s is the unused allowance, truncated to four. A cycle of q gives a
second cap when the allowance is small. Interchanging the contacts treats r. -/
def arm (x y : Entry) (k l i j s : ℕ) : ℕ :=
  let a := left x k i j
  let b := right y l i j
  match x,y with
  | .first,.last =>
    if 45 ≤ i+j+1 ∧ s ≤ 3 then score (min a (j+s)) (min b (i+s)) else score a b
  | _,_ => score a b

def mix (a b : ℕ) := a + b + 2*max a b

def pair (x y : Entry) (k l i j s : ℕ) : ℕ :=
  mix (arm x y k l i j s) (arm y x l k i j s)

def incoming (x y : Entry) (m k l s : ℕ) : ℕ :=
  ((List.range (m-4)).map fun a => pair x y k l (a+2) (m-1-(a+2)) s).sum

theorem full_score {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hm : 38 ≤ i+j+1) :
    score i j = 12 := by
  have hu := score_le i j
  unfold score row at *
  split_ifs <;> omega

theorem short_test : ∀ m : Fin 38, 2*m.val*40 ≤ 2120 + outgoing m := by
  decide +kernel

def kind (i : Fin 3) : Entry :=
  if i.val = 0 then .first else if i.val = 1 then .last else .outside

theorem cases_test : ∀ a : Fin 11, ∀ b : Fin 22, ∀ t : Fin 5,
    let m := a.val + 38
    let k := b.val + 2
    let s := t.val
    (m < 45 → s = 0) → k + 3 + s ≤ 102 - 2*m → ∀ u v : Fin 3,
    80*m + incoming (kind u) (kind v) m k (102-2*m-k-s) s ≤
      2120 + outgoing m + 48*(m-4) := by
  decide +kernel

theorem long_test (x y : Entry) {m k s : ℕ} (hm : 38 ≤ m) (hu : m ≤ 48) (hk : 2 ≤ k)
    (ht : s ≤ 4) (hz : m < 45 → s = 0) (hs : k+3+s ≤ 102-2*m) :
    80*m + incoming x y m k (102-2*m-k-s) s ≤ 2120 + outgoing m + 48*(m-4) := by
  have cover (z : Entry) : ∃ u : Fin 3, kind u = z := by
    cases z
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  obtain ⟨u,rfl⟩ := cover x
  obtain ⟨v,rfl⟩ := cover y
  have h := cases_test ⟨m-38,by omega⟩ ⟨k-2,by omega⟩ ⟨s,by omega⟩
  simp only [Nat.sub_add_cancel hm,Nat.sub_add_cancel hk] at h
  exact h hz hs u v

end Orchard.Depth
