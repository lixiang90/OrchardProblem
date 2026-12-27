module

public import Orchard.GapProducts

/-! Check integer combinations of equations from a ranked coordinate grid.
Each input identifies the points on each line by label. The first eighteen
labels are in order of increasing column, two points per column. -/
@[expose] public section
namespace Orchard.Gaps.Cert

/-- The index of a triple in colex order, for a < b < c. -/
def slot (a b c : ℕ) := a + b*(b-1)/2 + c*(c-1)*(c-2)/6

def edge (t a b c : ℕ) : Bool := (t >>> slot a b c) % 2 == 1

def row (r a : ℕ) := (r >>> (4*a)) % 16

def Grid (t r : ℕ) (x y : ℕ → ℝ) : Prop :=
  ∀ a b c : ℕ, a < b → b < c → c < 18 → edge t a b c →
    (x (b/2) - x (a/2)) * (y (row r c) - y (row r b)) =
    (x (c/2) - x (b/2)) * (y (row r b) - y (row r a))

structure Step where
  a : ℕ
  b : ℕ
  c : ℕ
  k : ℕ
  flip : Bool
  mult : ℕ

def unpack (u : ℕ) : Step :=
  ⟨u%32, (u >>> 5)%32, (u >>> 10)%32, (u >>> 15)%16,
   (u >>> 19)%2 == 1, (u >>> 20)%4096⟩

def Step.ok (s : Step) (t r : ℕ) : Bool :=
  let u := row r s.a
  let v := row r s.b
  let w := row r s.c
  decide (s.a < s.b) && decide (s.b < s.c) && decide (s.c < 18) && decide (s.k ≤ 8) &&
    edge t s.a s.b s.c && ((decide (u ≤ v) && decide (v ≤ w) && decide (w ≤ 9)) ||
      (decide (w ≤ v) && decide (v ≤ u) && decide (u ≤ 9)))

def stepBox (k a b u v : ℕ) :=
  if decide (u ≤ v) then rect k a b u v else rect k a b v u

def Step.left (s : Step) (r : ℕ) :=
  stepBox s.k (s.a/2) (s.b/2) (row r s.b) (row r s.c)

def Step.right (s : Step) (r : ℕ) :=
  stepBox s.k (s.b/2) (s.c/2) (row r s.a) (row r s.b)

def Step.pos (s : Step) (r : ℕ) := s.mult * (if s.flip then s.right r else s.left r)
def Step.neg (s : Step) (r : ℕ) := s.mult * (if s.flip then s.left r else s.right r)

variable {V x y : ℕ → ℝ} {t r : ℕ}

lemma ordered {k a b u v : ℕ} (h : Models V x y) (hk : k ≤ 8)
    (ha : a ≤ b) (hb : b ≤ 8) (hu : u ≤ v) (hv : v ≤ 9) :
    Enc V (stepBox k a b u v) 72 (factor x k * (x b - x a) * (y v - y u)) := by
  rw [stepBox,ite_eq_left (decide_eq_true hu)]
  exact rectangle h hk ha hb hu hv

lemma reversed {k a b u v : ℕ} (h : Models V x y) (hk : k ≤ 8)
    (ha : a ≤ b) (hb : b ≤ 8) (hu : v ≤ u) (hv : u ≤ 9) :
    Enc V (stepBox k a b u v) 72 (factor x k * (x b - x a) * (y u - y v)) := by
  rcases hu.eq_or_lt with e|hl
  · subst v; exact ordered h hk ha hb le_rfl hv
  rw [stepBox,ite_eq_right (by simp [hl.not_ge])]
  exact rectangle h hk ha hb hu hv

lemma Step.valid {s : Step} (hs : s.ok t r) (g : Grid t r x y) (h : Models V x y) :
    ∃ z : ℝ, Enc V (s.pos r) (s.mult * 72) z ∧ Enc V (s.neg r) (s.mult * 72) z := by
  simp only [ok,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hk⟩,he⟩,ho⟩ := hs
  have eq := g _ _ _ ha hb hc he
  have e : ∃ w : ℝ, Enc V (s.left r) 72 w ∧ Enc V (s.right r) 72 w := by
    unfold left right
    rcases ho with ⟨⟨hu,hv⟩,hw⟩ | ⟨⟨hu,hv⟩,hw⟩
    · refine ⟨_,ordered h hk (by omega) (by omega) hv hw,?_⟩
      rw [mul_assoc,eq,← mul_assoc]
      exact ordered h hk (by omega) (by omega) hu (hv.trans hw)
    refine ⟨_,reversed h hk (by omega) (by omega) hu (hv.trans hw),?_⟩
    rw [show y (row r s.b) - y (row r s.c) = -(y (row r s.c) - y (row r s.b)) by ring,
      mul_assoc,mul_neg,eq,← mul_neg,neg_sub,← mul_assoc]
    exact reversed h hk (by omega) (by omega) hv hw
  obtain ⟨w,hl,hr⟩ := e
  unfold pos neg
  split <;> exact ⟨_,Enc.scale _ (by first | exact hr | exact hl),
    Enc.scale _ (by first | exact hr | exact hl)⟩

/-- The last part of a certificate gives a nonzero nonnegative remainder.
Each 24-bit field is a monomial index and its multiplicity. -/
def residual : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, p, n => (p == n)
  | len+1, u, budget, p, n =>
    let m := (u >>> 10)%16384
    decide (0 < m) && decide (m ≤ budget) &&
      residual len (u >>> 24) (budget-m) p (n + m * atom (u%1024))

lemma residual_bound (hv : ∀ i, 0 < V i)
    {len u budget p n c d : ℕ} {a b : ℝ} (hp : Enc V p c a) (hn : Enc V n d b)
    (hc : c < base) (hd : d+budget < base)
    (hr : residual len u budget p n) : b ≤ a ∧ (0 < len → b < a) := by
  induction len generalizing u budget n d b with
  | zero =>
    rw [residual,beq_iff_eq] at hr
    subst p
    exact ⟨(hp.equal hn hc (by omega)).ge,by omega⟩
  | succ len ih =>
    simp only [residual,Bool.and_eq_true,decide_eq_true_eq] at hr
    obtain ⟨⟨hm,hle⟩,hr⟩ := hr
    have h := ih (hn.add ((Enc.one _ (u%1024)).scale ((u >>> 10)%16384))) (by omega) hr
    have h' := lt_of_lt_of_le (lt_add_of_pos_right b (mul_pos (Nat.cast_pos.mpr hm) (hv _))) h.1
    exact ⟨h'.le,fun _ => h'⟩

def run (t r lenR extra : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, budget, p, n => residual lenR extra budget p n
  | len+1, u, budget, p, n =>
    let s := unpack u
    s.ok t r && decide (s.mult * 72 ≤ budget) &&
      run t r lenR extra len (u >>> 32) (budget - s.mult*72) (p + s.pos r) (n + s.neg r)

lemma impossible (g : Grid t r x y) (h : Models V x y) (hv : ∀ i, 0 < V i)
    {lenR extra len u budget p n c : ℕ} {a : ℝ}
    (hp : Enc V p c a) (hn : Enc V n c a) (hc : c+budget < base)
    (hd : 0 < lenR) (hr : run t r lenR extra len u budget p n) : False := by
  induction len generalizing u budget p n c a with
  | zero =>
    rw [run] at hr
    exact (lt_irrefl a) ((residual_bound hv hp hn (by omega) hc hr).2 hd)
  | succ len ih =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at hr
    obtain ⟨⟨hs,hb⟩,hr⟩ := hr
    obtain ⟨z,hl,he⟩ := Step.valid hs g h
    exact ih (hp.add hl) (hn.add he) (by omega) hr

def check (t r len u lenR extra : ℕ) : Bool :=
  decide (0 < lenR) && run t r lenR extra len u (base-1) 0 0

theorem check_sound {len u lenR extra : ℕ} (hc : check t r len u lenR extra)
    (hx : Increasing x) (hy : Increasing y) : ¬ Grid t r x y := by
  intro g
  obtain ⟨V,h,hv⟩ := models hx hy
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact impossible g h hv Enc.zero Enc.zero (by decide) hc.1 hc.2

end Orchard.Gaps.Cert
