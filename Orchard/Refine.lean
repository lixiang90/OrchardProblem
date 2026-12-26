module

public import Orchard.Charge

/-! Use the coverage cost twice. First force a large component, then
subtract the cost of all centres on a largest irreducible cubic. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical
variable {P : Finset Point} {T : Point → Finset CubicForm}

lemma big_component (h : Competitive P) (hn : 6592 ≤ P.card) (hu : P.card ≤ 8091)
    (ht : ∀ p, ∀ F ∈ T p, ZeroAt F p)
    (hb : (∑ p ∈ P, (T p).card) + 2*slack P ≤ 27*P.card)
    (hw : (∑ p ∈ P, (9*(T p).card + (omitted P T p).card)) +
      20*slack P ≤ 245*P.card) :
    ∃ F : CubicForm, F.irred ∧ 246 ≤ (onCubic P F).card := by
  by_contra! no
  have hc (F : CubicForm) (hf : F.irred) : (onCubic P F).card ≤ 244+1 :=
    Nat.le_of_lt_succ (no F hf)
  have hh := sum_le_sum (s := P) fun p hp =>
    point_cost (by decide) hc (conic_186 h hn) hp (ht p)
  simp only [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at hh hw
  have hz := slack_limit h
  have hd := Nat.mul_le_mul_right (removed P 55).card hu
  have h₁ := Nat.mul_le_mul_left P.card hn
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

lemma inside_cost {F : CubicForm} (h : Competitive P) (hn : 6592 ≤ P.card)
    (ht : ∀ p, ∀ G ∈ T p, ZeroAt G p) (hm : 246 ≤ (onCubic P F).card)
    (hmax : ∀ G : CubicForm, G.irred → (onCubic P G).card ≤ (onCubic P F).card) :
    9*P.card ≤ (∑ p ∈ onCubic P F, (9*(T p).card + (omitted P T p).card)) +
      9*(1+(removed P 55).card) := by
  let A := onCubic P F
  have localBound (p) (hp : p ∈ A) : 9*P.card ≤
      A.card * (9*(T p).card + (omitted P T p).card) + 9*(1+(removed P 55).card) := by
    have hh := point_cost (b := A.card) ((by decide : 244 ≤ 246).trans hm) (fun G hg => (hmax G hg).trans
      (Nat.le_succ _)) (conic_186 h hn) (mem_filter.mp hp).1 (ht p)
    have hh' : 9 ≤ A.card := (by decide : 9 ≤ 246).trans hm
    nlinarith only [hh,Nat.mul_le_mul_right (omitted P T p).card hh']
  have hv := sum_le_sum localBound
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,← mul_add] at hv
  exact le_of_mul_le_mul_left hv (show 0 < A.card from (by decide : 0 < 246).trans_le hm)

theorem refined_concentration (h : Competitive P) (hn : 6592 ≤ P.card)
    (hu : P.card ≤ 8091) : AlmostCubic P 245 := by
  obtain ⟨T,ht,hb,hw⟩ := h.sparse (by omega)
  obtain ⟨F,hf,hm,hmax⟩ := largest_irred (big_component h hn hu ht hb hw)
  refine ⟨F,hf,?_⟩
  have hi := inside_cost h hn ht hm hmax
  let A := onCubic P F
  let w (p) := 9*(T p).card + (omitted P T p).card
  have ha : A ⊆ P := filter_subset _ _
  have ho := sum_le_sum (s := P \ A) (fun p hp => external_cost hf hp (ht p))
  rw [sum_const,smul_eq_mul] at ho
  have he := sum_sdiff ha (f := w)
  change (∑ p ∈ P, w p) + 20*slack P ≤ 245*P.card at hw
  change 9*P.card ≤ (∑ p ∈ A, w p) + 9*(1+(removed P 55).card) at hi
  change (P \ A).card * A.card ≤ ∑ p ∈ P \ A, w p at ho
  have hz := slack_limit h
  have hh : (P \ A).card*A.card ≤ 236*P.card + 9 := by omega
  by_contra! n
  have h₁ : 246 ≤ (P \ A).card := n
  have h₂ : 246 ≤ A.card := hm
  have h₃ := card_sdiff_add_card_eq_card ha
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h₁
  rw [hd] at h₃ hh
  nlinarith only [hn,h₃,hh,Nat.mul_le_mul_left d h₂]

end Orchard
