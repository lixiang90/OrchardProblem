module

public import Orchard.ConicRuns

/-! Use the coverage cost twice. First force a large component, then
subtract the cost of all centres on a largest irreducible cubic. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical
variable {P : Finset Point} {T : Point → Finset CubicForm}

lemma big_component (h : Competitive P) (hn : 1825 ≤ P.card) :
    ∃ F : CubicForm, F.irred ∧ 139 ≤ (onCubic P F).card := by
  by_contra! no
  have hc (F : CubicForm) (hf : F.irred) : (onCubic P F).card ≤ 137+1 :=
    Nat.le_of_lt_succ (no F hf)
  have hq := conic_115 h (by omega)
  have hz : (removed P 22).card = 0 := by
    obtain ⟨T,ht,hw⟩ := h.net_price (by omega) 137 (by decide)
    have hh := sum_le_sum (s := P) fun p hp =>
      point_cost (by decide) hc hq hp (ht p)
    unfold billAt at hw
    simp only [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at hh hw
    have hl := slack_limit h
    have ht₀ : P.card ≤ 1887 + (removed P 22).card := by
      by_contra! hn'
      have ht' := Nat.mul_le_mul_left P.card hn'
      rw [Nat.mul_succ,mul_add] at ht'
      omega
    have h₁ : P.card ≤ 2076 := by
      have := removed_limit h 22
      omega
    by_contra! e
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero e)
    obtain ⟨l,hl,hm⟩ := mem_biUnion.mp hp
    have hs : onLine P l ⊆ removed P 22 := fun x hx => mem_biUnion.mpr ⟨l,hl,hx⟩
    have h₂ := (mem_filter.mp hl).2.trans_le (card_le_card hs)
    have h₃ := Nat.mul_le_mul_left P.card hn
    have hd' := Nat.mul_le_mul_right (removed P 22).card h₁
    omega
  obtain ⟨T,ht,hw⟩ := h.net_price (by omega) 43 (by decide)
  have hh (p) (hp : p ∈ P) : 602 ≤ billAt T P 43 p := by
    have := point_cost (by decide) hc hq hp (ht p)
    unfold billAt
    by_cases ht : 14 ≤ (T p).card <;> omega
  have hv := sum_le_sum hh
  rw [sum_const,smul_eq_mul] at hv
  omega

lemma largest_irred {a : ℕ}
    (h : ∃ F : CubicForm, F.irred ∧ a ≤ (onCubic P F).card) :
    ∃ F : CubicForm, F.irred ∧ a ≤ (onCubic P F).card ∧
      ∀ G : CubicForm, G.irred → (onCubic P G).card ≤ (onCubic P F).card := by
  let S := P.powerset.filter fun A => ∃ F : CubicForm, F.irred ∧ onCubic P F = A
  have mem (G : CubicForm) (hg : G.irred) : onCubic P G ∈ S :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),G,hg,rfl⟩
  obtain ⟨G,hg,ha⟩ := h
  obtain ⟨A,hA,hmax⟩ := exists_max_image S card ⟨_,mem G hg⟩
  obtain ⟨F,hf,rfl⟩ := (mem_filter.mp hA).2
  exact ⟨F,hf,ha.trans (hmax _ (mem G hg)),fun H hH => hmax _ (mem H hH)⟩

lemma inside_cost {F : CubicForm} (h : Competitive P) (hn : 1825 ≤ P.card)
    (ht : ∀ p, ∀ G ∈ T p, ZeroAt G p) (hm : 139 ≤ (onCubic P F).card)
    (hmax : ∀ G : CubicForm, G.irred → (onCubic P G).card ≤ (onCubic P F).card) :
    9*P.card ≤ (∑ p ∈ onCubic P F, (9*(T p).card + (omitted P T p).card)) +
      9*(1+(removed P 22).card) := by
  let A := onCubic P F
  have localBound (p) (hp : p ∈ A) : 9*P.card ≤
      A.card * (9*(T p).card + (omitted P T p).card) + 9*(1+(removed P 22).card) := by
    have hh := point_cost (b := A.card) ((by decide : 137 ≤ 139).trans hm) (fun G hg => (hmax G hg).trans
      (Nat.le_succ _)) (conic_115 h (by omega)) (mem_filter.mp hp).1 (ht p)
    have hh' : 9 ≤ A.card := (by decide : 9 ≤ 139).trans hm
    nlinarith only [hh,Nat.mul_le_mul_right (omitted P T p).card hh']
  have hv := sum_le_sum localBound
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,← mul_add] at hv
  exact le_of_mul_le_mul_left hv (show 0 < A.card from (by decide : 0 < 139).trans_le hm)

theorem refined_concentration (h : Competitive P) (hn : 1825 ≤ P.card) :
    AlmostCubic P 138 := by
  obtain ⟨T,ht,hw⟩ := h.net_price (by omega) 9 (by decide)
  obtain ⟨F,hf,hm,hmax⟩ := largest_irred (big_component h hn)
  refine ⟨F,hf,?_⟩
  have hi := inside_cost h hn ht hm hmax
  let A := onCubic P F
  let w (p) := 9*(T p).card + (omitted P T p).card
  have ha : A ⊆ P := filter_subset _ _
  have ho := sum_le_sum (s := P \ A) (fun p hp => external_cost hf hp (ht p))
  rw [sum_const,smul_eq_mul] at ho
  have he := sum_sdiff ha (f := w)
  change 6*(∑ p ∈ P, w p) + 100*slack P + 486 ≤ 824*P.card at hw
  change 9*P.card ≤ (∑ p ∈ A, w p) + 9*(1+(removed P 22).card) at hi
  change (P \ A).card * A.card ≤ ∑ p ∈ P \ A, w p at ho
  have hz := slack_limit h
  have hh : 6*((P \ A).card*A.card) + 432 ≤ 770*P.card := by omega
  by_contra! n
  have h₁ : 139 ≤ (P \ A).card := n
  have h₂ : 139 ≤ A.card := hm
  have h₃ := card_sdiff_add_card_eq_card ha
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h₁
  rw [hd] at h₃ hh
  nlinarith only [hn,h₃,hh,Nat.mul_le_mul_left d h₂]

end Orchard
