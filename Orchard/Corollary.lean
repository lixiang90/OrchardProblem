module

public import Orchard.PolygonFacts

/-! Corollary 1.6 with the slowly growing cutoff written using exp twice.
For n large and K ≥ 1, exp (exp (K^d)) ≤ n is exactly K ≤ (log log n)^(1/d).
The error bound is uniform in all such K. -/
@[expose] public section
noncomputable section
open Real Finset
open scoped Classical
namespace Orchard

lemma model_ordinary {X : Finset Point} (h : Model X) : N X 2 ≤ X.card + 21 := by
  rcases h with h|h|h
  · have := line_ordinary h
    omega
  · by_cases he : 8 ≤ X.card
    · have := (polygon_facts X h he).base
      omega
    have ha := general_bound X
    have hb := Nat.mul_le_mul_right X.card (show X.card ≤ 7 by omega)
    omega
  · obtain ⟨f,hf,_⟩ := coset_count h
    omega

def SlowStructure : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∀ ε : ℝ, 0 < ε → ∃ L : ℕ,
    ∀ (P : Finset Point), L ≤ P.card → ∀ K : ℝ, 1 ≤ K →
      exp (exp (K^d)) ≤ (P.card : ℝ) → Few P K →
      ∃ Q X, Nonempty (View P Q) ∧ Model X ∧
        ((edits X Q).card : ℝ) ≤ ε * P.card ∧ N X 2 ≤ X.card + 21

theorem corollary_1_6 (s : FullStructure) : SlowStructure := by
  obtain ⟨c,B,hc,hs⟩ := s
  refine ⟨c*2,by omega,?_⟩
  intro ε hε
  let u := max (c : ℝ) ((B : ℝ) / ε)
  obtain ⟨L,hL⟩ := exists_nat_gt (max (exp (exp (c*u))) ((B : ℝ) * u / ε))
  refine ⟨L,?_⟩
  intro P hn K hK he hf
  have hl := hL.le.trans ((Nat.cast_le (α := ℝ)).mpr hn)
  have hk : K ≤ K^c := le_self_pow₀ hK (by omega : c ≠ 0)
  have hpos : 0 < K := zero_lt_one.trans_le hK
  have hp := pow_nonneg hpos.le c
  rw [pow_mul] at he
  have h : Large P K c ∧ (B : ℝ)*K ≤ ε * P.card := by
    rcases le_total (K^c) u with hu|hu
    · refine ⟨(exp_le_exp.mpr (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu
        (Nat.cast_nonneg c)))).trans ((le_max_left _ _).trans hl),?_⟩
      have h₁ := (le_max_right _ _).trans hl
      have h₂ := (div_le_iff₀ hε).mp h₁
      rw [mul_comm (P.card : ℝ)] at h₂
      exact (mul_le_mul_of_nonneg_left (hk.trans hu) (Nat.cast_nonneg B)).trans h₂
    · obtain ⟨h₁,h₂⟩ := max_le_iff.mp hu
      have h₃ : (K^c)^2 ≤ (P.card : ℝ) := by
        have h₄ := add_one_le_exp ((K^c)^2)
        have h₅ := add_one_le_exp (exp ((K^c)^2))
        linarith
      refine ⟨(exp_le_exp.mpr (exp_le_exp.mpr ?_)).trans he,?_⟩
      · rw [sq]
        exact mul_le_mul_of_nonneg_right h₁ hp
      calc
        _ ≤ (K^c*ε)*K^c := mul_le_mul ((div_le_iff₀ hε).mp h₂) hk hpos.le
          (mul_nonneg hp hε.le)
        _ = ε * (K^c)^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h₃ hε.le
  obtain ⟨Q,X,v,hm,hed⟩ := hs K hpos P h.1 hf
  exact ⟨Q,X,v,hm,hed.trans h.2,model_ordinary hm⟩

end Orchard
