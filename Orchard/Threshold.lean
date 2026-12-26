module

public import Orchard.Pencil

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Orchard

/-- A sufficient threshold in the argument using Proposition 5.3 at K = 1. -/
def coarseThreshold : ℕ := 2^134

/-- Only used for n ≥ 3, so natural subtraction gives the usual floor. -/
def orchardNumber (n : ℕ) := n * (n - 3) / 6 + 1

lemma floor_iff {t n : ℕ} (hn : 3 ≤ n) :
    t ≤ orchardNumber n ↔ 6 * t + 3 * n ≤ n * n + 6 := by
  have he : n * (n - 3) + 3 * n = n * n := by
    rw [mul_comm 3, ← mul_add, Nat.sub_add_cancel hn]
  unfold orchardNumber
  omega

private lemma absorb {m e E s t r : ℕ}
    (hm : 60 * e + 48 ≤ m)
    (ht : 12 * t + E + 6*m ≤ 2*(m*m) + 12)
    (hs : m*s ≤ e*(5*E + 6*m)) (hr : r ≤ t + e*e + s) :
    6*r + 3*(e+m) ≤ (e+m)*(e+m) + 6 := by
  have h : 12*s ≤ E + 72*e := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m by omega)
    nlinarith only [hs, Nat.mul_le_mul_right E (show 60*e ≤ m by omega)]
  have h' : 10*e*e + 78*e ≤ 4*m*e := by
    have hu : 10*e + 78 ≤ 4*m := by omega
    nlinarith only [Nat.mul_le_mul_right e hu]
  nlinarith only [h,h',ht,hr]

/-- The numerical part of the orchard bound holds even with a linear fraction
of exterior points. No appeal to coset stability or to any asymptotic estimate. -/
theorem near_cubic {P A : Finset Point} (ha : A ⊆ P)
    {G : Type} [AddCommGroup G] (C : Chords A G)
    (tors : TorsionBounds C.labels) (pencils : ∀ p ∈ P \ A, C.Pencil p)
    (hm : 60 * (P \ A).card + 48 ≤ A.card) :
    N P 3 ≤ orchardNumber P.card := by
  have eq := card_sdiff_add_card_eq_card ha
  have ht := C.bound tors (by omega)
  have hs := sum_le_sum (s := P \ A) fun p hp =>
    C.pencil_bound (mem_sdiff.mp hp).2 (pencils p hp)
  rw [← mul_sum,sum_const,smul_eq_mul] at hs
  rw [floor_iff (by omega), ← eq]
  exact absorb hm ht hs (mixed_bound ha)

lemma floor_lower {t n : ℕ} (hn : 3 ≤ n) (ht : orchardNumber n ≤ t) :
    n*n + 1 ≤ 6*t + 3*n := by
  have he : n * (n - 3) + 3 * n = n * n := by
    rw [mul_comm 3, ← mul_add, Nat.sub_add_cancel hn]
  unfold orchardNumber at ht
  omega

/-- Quantitative content of (9.2), including the equality case. -/
lemma counter_budget {P : Finset Point} (hn : 3 ≤ P.card)
    (ht : orchardNumber P.card ≤ N P 3) :
    N P 2 ≤ P.card ∧ ∀ l ∈ spanned P, weight P l ≤ 2 * P.card := by
  have lower := floor_lower hn ht
  have h := general_bound P
  constructor
  · omega
  intro l hl
  by_cases he : (onLine P l).card = 3
  · rw [weight, offDiag_card, he]
    omega
  have hw := one_line_bound hl he
  omega

lemma small_line {k n : ℕ} (hn : coarseThreshold ≤ n) (hk : k*k - k ≤ 2*n) : 2^66 * k ≤ n := by
  unfold coarseThreshold at hn
  norm_num at hn ⊢
  have h : k*k ≤ 4*n := by
    by_cases h' : k ≤ 1
    · have hh := Nat.mul_le_mul h' h'
      omega
    have h₂ : 2*k ≤ k*k := Nat.mul_le_mul_right k (by omega)
    omega
  have h₁ : (2^66*k)*(2^66*k) ≤ n*n := by
    have he : (2^66*k)*(2^66*k) = 2^132*(k*k) := by ring
    rw [he]
    calc
      _ ≤ 2^132*(4*n) := Nat.mul_le_mul_left _ h
      _ = 2^134*n := by ring
      _ ≤ n*n := Nat.mul_le_mul_right _ (by norm_num; exact hn)
  norm_num at h₁
  by_contra! hc
  exact (not_lt_of_ge h₁) (Nat.mul_lt_mul_of_lt_of_lt hc hc)

lemma small_cover {P : Finset Point} (hn : coarseThreshold ≤ P.card)
    (hw : ∀ l ∈ spanned P, weight P l ≤ 2 * P.card)
    {T : Finset Flat} (hT : T ⊆ spanned P) (hc : T.card ≤ 2^64) :
    4 * (∑ l ∈ T, (onLine P l).card) ≤ P.card := by
  have h : ∀ l ∈ T, 2^66 * (onLine P l).card ≤ P.card := by
    intro l hl
    have h' := hw l (hT hl)
    rw [weight, offDiag_card] at h'
    exact small_line hn h'
  have H := sum_le_sum h
  rw [← mul_sum,sum_const,smul_eq_mul] at H
  have h' := H.trans (Nat.mul_le_mul_right _ hc)
  norm_num at h'
  omega

/-- The portions of Proposition 5.3 needed here. The first branch packages
the real cubic facts of §2 and the polar bound. The other branches retain
only the covering inequalities, with singleton lines absorbed explicitly. -/
def CubicCase (P : Finset Point) : Prop :=
  ∃ A ⊆ P, (P \ A).card ≤ 2^75 + 1 ∧
  ∃ (G : Type) (_ : AddCommGroup G) (C : Chords A G),
    TorsionBounds C.labels ∧ ∀ p ∈ P \ A, C.Pencil p

def CoverCase (P : Finset Point) : Prop :=
  ∃ T ⊆ spanned P, T.card ≤ 2^64 ∧
    P.card ≤ 2 * (∑ l ∈ T, (onLine P l).card) + 2^89

def GeometricInput : Prop :=
  ∀ P : Finset Point, N P 2 ≤ P.card → CubicCase P ∨ CoverCase P

/-- A precise formal statement of the upper bound with a specified cutoff. -/
def OrchardFrom (n : ℕ) : Prop :=
  ∀ P : Finset Point, n ≤ P.card → N P 3 ≤ orchardNumber P.card

/-- Green–Tao Theorem 1.3 with the geometric premise displayed explicitly. -/
theorem orchard_of_geometry (geom : GeometricInput) : OrchardFrom coarseThreshold := by
  intro P hn
  have hn' : 2^134 ≤ P.card := hn
  norm_num at hn'
  by_contra ht
  obtain ⟨ho,hw⟩ := counter_budget (by omega : 3 ≤ P.card) (le_of_not_ge ht)
  rcases geom P ho with h|h
  · obtain ⟨A,ha,he,G,inst,C,htor,hp⟩ := h
    have eq := card_sdiff_add_card_eq_card ha
    norm_num at he
    exact ht (near_cubic ha C htor hp (by omega))
  · obtain ⟨T,hT,hc,hb⟩ := h
    have hu := small_cover hn hw hT hc
    norm_num at hb
    omega

end Orchard
