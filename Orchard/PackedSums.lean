module

public import Orchard.IncidenceTests

/-! Nonnegative sparse polynomials. A number records a list of monomials
by adding powers of a common base. With fewer terms than the base this
is injective up to permutation. All arithmetic used by the checker is natural. -/
@[expose] public section
namespace Orchard.Gaps.Cert

def base : ℕ := 1048576

def weight (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | i::t => f i + weight f t

def value (V : ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | i::t => V i + value V t

def atom (i : ℕ) : ℕ := 1 <<< (20*i)

lemma power (i : ℕ) : atom i = base ^ i := by
  rw [atom,Nat.shiftLeft_eq,one_mul,pow_mul]
  rfl

def down : List ℕ → List ℕ
  | [] => []
  | 0::t => down t
  | (i+1)::t => i::down t

lemma parts (V : ℕ → ℝ) (l : List ℕ) :
    (down l).length ≤ l.length ∧
    weight atom l = l.count 0 + base * weight atom (down l) ∧
    value V l = l.count 0 * V 0 + value (fun i => V (i+1)) (down l) := by
  induction l with
  | nil => simp [down,weight,value]
  | cons i t ih =>
    obtain ⟨h,he,hv⟩ := ih
    cases i with
    | zero =>
      simp only [down,List.length_cons,weight,value,List.count_cons_self,he,hv,
        Nat.cast_add,Nat.cast_one]
      refine ⟨by omega,?_,?_⟩
      · rw [power,pow_zero]; omega
      ring
    | succ i =>
      simp only [down,List.length_cons,weight,value,List.count_cons_of_ne (Nat.succ_ne_zero _),he,hv]
      refine ⟨by omega,?_,?_⟩
      · rw [power,power,pow_succ]; ring
      ring

theorem unique (l r : List ℕ) (hl : l.length < base) (hr : r.length < base)
    (e : weight atom l = weight atom r) (V : ℕ → ℝ) : value V l = value V r := by
  suffices h : ∀ n : ℕ, ∀ l r : List ℕ, l.length < base → r.length < base →
      weight atom l < n → weight atom l = weight atom r →
      ∀ V : ℕ → ℝ, value V l = value V r from
    h (weight atom l + 1) l r hl hr (Nat.lt_succ_self _) e V
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro a b ha hb h he f
    have z (a : List ℕ) (hh : weight atom a = 0) : a = [] := by
      cases a with
      | nil => rfl
      | cons i l =>
        have hp : 0 < atom i := by rw [power]; exact pow_pos (by decide) _
        rw [weight] at hh
        omega
    by_cases hz : weight atom a = 0
    · rw [z a hz, z b (he.symm.trans hz)]
    obtain ⟨la,wa,va⟩ := parts f a
    obtain ⟨lb,wb,vb⟩ := parts f b
    have ca := (List.count_le_length (a := 0) (l := a)).trans_lt ha
    have cb := (List.count_le_length (a := 0) (l := b)).trans_lt hb
    have hc : a.count 0 = b.count 0 := by unfold base at *; omega
    have hd : weight atom (down a) = weight atom (down b) := by unfold base at *; omega
    have ht : weight atom (down a) < n := by unfold base at *; omega
    rw [va,vb,hc,ih _ _ (la.trans_lt ha) (lb.trans_lt hb) ht hd]

def Enc (V : ℕ → ℝ) (n bound : ℕ) (x : ℝ) : Prop :=
  ∃ l : List ℕ, l.length ≤ bound ∧ weight atom l = n ∧ value V l = x

variable {V : ℕ → ℝ} {n m c d : ℕ} {x y : ℝ}

lemma Enc.zero : Enc V 0 0 0 := ⟨[],le_rfl,rfl,rfl⟩

lemma Enc.one (V : ℕ → ℝ) (i : ℕ) : Enc V (atom i) 1 (V i) :=
  ⟨[i],le_rfl,by simp [weight],by simp [value]⟩

lemma Enc.add (h : Enc V n c x) (g : Enc V m d y) : Enc V (n+m) (c+d) (x+y) := by
  obtain ⟨l,hl,rfl,rfl⟩ := h
  obtain ⟨r,hr,rfl,rfl⟩ := g
  refine ⟨l++r,by simpa using Nat.add_le_add hl hr,?_⟩
  clear hl
  induction l with
  | nil => simp [weight,value]
  | cons i l ih => simp only [List.cons_append,weight,value,ih.1,ih.2,add_assoc,and_self]

lemma Enc.scale (k : ℕ) (h : Enc V n c x) : Enc V (k*n) (k*c) (k*x) := by
  induction k with
  | zero => simpa using (Enc.zero (V := V))
  | succ k ih => simpa only [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul] using ih.add h

lemma Enc.weaken (h : Enc V n c x) (he : c ≤ d) : Enc V n d x := by
  obtain ⟨l,hl,e,v⟩ := h
  exact ⟨l,hl.trans he,e,v⟩

lemma Enc.equal (h : Enc V n c x) (g : Enc V n d y) (hc : c < base) (hd : d < base) :
    x = y := by
  obtain ⟨l,hl,rfl,rfl⟩ := h
  obtain ⟨r,hr,he,rfl⟩ := g
  exact unique _ _ (hl.trans_lt hc) (hr.trans_lt hd) he.symm V

end Orchard.Gaps.Cert
