module

public import Orchard.PackedSums

/-! Products of positive coordinate gaps. The distinct pair sums in the
eight marks implement commutativity of the two horizontal factors. -/
@[expose] public section
namespace Orchard.Gaps.Cert

def mark : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | 3 => 9
  | 4 => 15
  | 5 => 22
  | 6 => 32
  | _ => 34

def index (k i j : ℕ) : ℕ :=
  (if k == 8 then i else 8 + mark k + mark i) * 10 + j

noncomputable def gap (x : ℕ → ℝ) (i : ℕ) := x (i+1) - x i

noncomputable def factor (x : ℕ → ℝ) (k : ℕ) := if k = 8 then 1 else gap x k

def Increasing (x : ℕ → ℝ) := ∀ i < 9, x i < x (i+1)

def Models (V x y : ℕ → ℝ) := ∀ k ≤ 8, ∀ i < 8, ∀ j < 9,
  V (index k i j) = factor x k * gap x i * gap y j

lemma unique_mark {k i s t : ℕ} (hk : k < 8) (hi : i < 8) (hs : s < 8) (ht : t < 8)
    (h : mark k + mark i = mark s + mark t) :
    (k = s ∧ i = t) ∨ (k = t ∧ i = s) := by
  have all : ∀ a b c d : Fin 8, mark a + mark b = mark c + mark d →
      (a.val = c.val ∧ b.val = d.val) ∨ (a.val = d.val ∧ b.val = c.val) := by
    decide +kernel
  exact all ⟨_,hk⟩ ⟨_,hi⟩ ⟨_,hs⟩ ⟨_,ht⟩ h

lemma models {x y : ℕ → ℝ} (hx : Increasing x) (hy : Increasing y) :
    ∃ V : ℕ → ℝ, Models V x y ∧ ∀ i, 0 < V i := by
  have ex (n : ℕ) : ∃ v : ℝ, 0 < v ∧ ∀ k ≤ 8, ∀ i < 8, ∀ j < 9,
      n = index k i j → v = factor x k * gap x i * gap y j := by
    by_cases h : ∃ s ≤ 8, ∃ t < 8, ∃ u < 9, n = index s t u
    · obtain ⟨s,hs,t,ht,u,hu,rfl⟩ := h
      refine ⟨factor x s * gap x t * gap y u,?_,?_⟩
      · have hp : 0 < factor x s := by
          unfold factor
          split
          · exact one_pos
          exact sub_pos.mpr (hx _ (by omega))
        exact mul_pos (mul_pos hp (sub_pos.mpr (hx t (by omega)))) (sub_pos.mpr (hy _ hu))
      intro k hk i hi j hj e
      simp only [index,beq_iff_eq] at e
      split_ifs at e <;> try omega
      · rw [show s = k by omega,show t = i by omega,show u = j by omega]
      have hh := unique_mark (k := s) (by omega) ht (i := t) (s := k) (by omega) hi
        (by omega)
      rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [show u = j by omega]
      rw [show u = j by omega]
      simp only [factor,ite_eq_right (show s ≠ 8 by omega),ite_eq_right (show t ≠ 8 by omega)]
      ring
    exact ⟨1,one_pos,fun k hk i hi j hj e => False.elim (h ⟨k,hk,i,hi,j,hj,e⟩)⟩
  choose V hp he using ex
  exact ⟨V,fun k hk i hi j hj => he _ k hk i hi j hj rfl,hp⟩

def horizontal (k a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => horizontal k a n + atom (index k (a+n) 0)

def vertical (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => vertical b n + atom (b+n)

def rect (k a c b d : ℕ) := horizontal k a (c-a) * vertical b (d-b)

variable {V x y : ℕ → ℝ}

lemma cell (h : Models V x y) {k i j : ℕ} (hk : k ≤ 8) (hi : i < 8) (hj : j < 9) :
    Enc V (atom (index k i 0)*atom j) 1 (factor x k * gap x i * gap y j) := by
  rw [power,power,← pow_add,← power,show index k i 0 + j = index k i j by simp [index],
      ← h k hk i hi j hj]
  exact Enc.one _ _

lemma col (h : Models V x y) {k i b n : ℕ} (hk : k ≤ 8) (hi : i < 8) (hb : b+n ≤ 9) :
    Enc V (atom (index k i 0)*vertical b n) n
      (factor x k * gap x i * (y (b+n)-y b)) := by
  induction n with
  | zero => simpa [vertical] using (Enc.zero (V := V))
  | succ n ih =>
    have he := (ih (by omega)).add (cell h hk hi (j := b+n) (by omega))
    rw [vertical,mul_add,Nat.add_succ]
    convert he using 1
    simp only [gap,Nat.succ_eq_add_one]
    ring_nf

lemma rectangle (h : Models V x y) {k a c b d : ℕ} (hk : k ≤ 8) (ha : a ≤ c)
    (hc : c ≤ 8) (hb : b ≤ d) (hd : d ≤ 9) :
    Enc V (rect k a c b d) 72 (factor x k * (x c - x a) * (y d - y b)) := by
  have aux (m : ℕ) (hm : a+m ≤ 8) :
      Enc V (horizontal k a m * vertical b (d-b)) (m*(d-b))
        (factor x k * (x (a+m) - x a) * (y d - y b)) := by
    induction m with
    | zero => simpa [horizontal] using (Enc.zero (V := V))
    | succ m ih =>
      have e := col h hk (i := a+m) (b := b) (n := d-b) (by omega) (by omega)
      rw [Nat.add_sub_of_le hb] at e
      have he := (ih (by omega)).add e
      rw [horizontal,add_mul,Nat.succ_mul,Nat.add_succ]
      convert he using 1
      simp only [gap,Nat.succ_eq_add_one]
      ring
  have he := aux (c-a) (by omega)
  rw [Nat.add_sub_of_le ha] at he
  exact he.weaken (Nat.mul_le_mul (show c-a ≤ 8 by omega) (show d-b ≤ 9 by omega))

end Orchard.Gaps.Cert
