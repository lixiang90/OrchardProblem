module

public import Orchard.Prices

/-! Use the coverage cost twice. First force a large component, then
subtract the cost of all centres on a largest irreducible cubic. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical
variable {P : Finset Point} {T : Point → Finset CubicForm}

lemma conic_131 (h : Competitive P) (hn : 2188 ≤ P.card) (D : Conic) :
    (onConic P D).card ≤ 131 := by
  obtain ⟨he,hb⟩ := conic_bounds h (h.cover19 (by omega)) D
  by_contra! hu
  have hh := Nat.mul_le_mul_left ((onConic P D).card-132)
    (show 2*(onConic P D).card + 2*132 ≤ P.card by omega)
  nlinarith only [hh,he,hn,Nat.sub_add_cancel (show 132 ≤ (onConic P D).card from hu),
    congrArg (fun y => y*P.card) (Nat.sub_add_cancel (show 132 ≤ (onConic P D).card from hu)),
    congrArg (fun y => y*(onConic P D).card) (Nat.sub_add_cancel
      (show 132 ≤ (onConic P D).card from hu))]

lemma big_component (h : Competitive P) (hn : 2188 ≤ P.card) (hu : P.card ≤ 8091) :
    ∃ F : CubicForm, F.irred ∧ 147 ≤ (onCubic P F).card := by
  by_contra! no
  have hc (F : CubicForm) (hf : F.irred) : (onCubic P F).card ≤ 145+1 :=
    Nat.le_of_lt_succ (no F hf)
  have hq := conic_131 h hn
  have hz : (removed P 14).card = 0 := by
    obtain ⟨T,ht,hw⟩ := h.price (by omega) 145 (by decide)
    have hh := sum_le_sum (s := P) fun p hp =>
      point_cost (by decide) hc hq hp (ht p)
    unfold billAt at hw
    simp only [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at hh hw
    have hl := slack_limit h
    have hd := Nat.mul_le_mul_right (removed P 14).card hu
    have hj : 6*(P.card*P.card)+15336*(removed P 14).card ≤ 13392*P.card := by omega
    have h₁ : P.card ≤ 2232 := by
      by_contra! h₁
      have := Nat.mul_le_mul_right P.card h₁
      omega
    by_contra! e
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero e)
    obtain ⟨l,hl,hm⟩ := mem_biUnion.mp hp
    have hs : onLine P l ⊆ removed P 14 := fun x hx => mem_biUnion.mpr ⟨l,hl,hx⟩
    have h₂ := (mem_filter.mp hl).2.trans_le (card_le_card hs)
    have h₃ := Nat.mul_le_mul_left P.card hn
    have hd' := Nat.mul_le_mul_right (removed P 14).card h₁
    omega
  obtain ⟨T,ht,hw⟩ := h.price (by omega) 12 (by decide)
  have hh (p) (hp : p ∈ P) : 192 ≤ billAt T P 12 p := by
    have := point_cost (by decide) hc hq hp (ht p)
    unfold billAt
    by_cases ht : 16 ≤ (T p).card <;> omega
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

lemma inside_cost {F : CubicForm} (h : Competitive P) (hn : 2188 ≤ P.card)
    (ht : ∀ p, ∀ G ∈ T p, ZeroAt G p) (hm : 147 ≤ (onCubic P F).card)
    (hmax : ∀ G : CubicForm, G.irred → (onCubic P G).card ≤ (onCubic P F).card) :
    9*P.card ≤ (∑ p ∈ onCubic P F, (9*(T p).card + (omitted P T p).card)) +
      9*(1+(removed P 14).card) := by
  let A := onCubic P F
  have localBound (p) (hp : p ∈ A) : 9*P.card ≤
      A.card * (9*(T p).card + (omitted P T p).card) + 9*(1+(removed P 14).card) := by
    have hh := point_cost (b := A.card) ((by decide : 145 ≤ 147).trans hm) (fun G hg => (hmax G hg).trans
      (Nat.le_succ _)) (conic_131 h hn) (mem_filter.mp hp).1 (ht p)
    have hh' : 9 ≤ A.card := (by decide : 9 ≤ 147).trans hm
    nlinarith only [hh,Nat.mul_le_mul_right (omitted P T p).card hh']
  have hv := sum_le_sum localBound
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,← mul_add] at hv
  exact le_of_mul_le_mul_left hv (show 0 < A.card from (by decide : 0 < 147).trans_le hm)

theorem refined_concentration (h : Competitive P) (hn : 2188 ≤ P.card)
    (hu : P.card ≤ 8091) : AlmostCubic P 146 := by
  obtain ⟨T,ht,hw⟩ := h.price (by omega) 9 (by decide)
  obtain ⟨F,hf,hm,hmax⟩ := largest_irred (big_component h hn hu)
  refine ⟨F,hf,?_⟩
  have hi := inside_cost h hn ht hm hmax
  let A := onCubic P F
  let w (p) := 9*(T p).card + (omitted P T p).card
  have ha : A ⊆ P := filter_subset _ _
  have ho := sum_le_sum (s := P \ A) (fun p hp => external_cost hf hp (ht p))
  rw [sum_const,smul_eq_mul] at ho
  have he := sum_sdiff ha (f := w)
  change 6*(∑ p ∈ P, w p) + 145*slack P + 486 ≤ 874*P.card at hw
  change 9*P.card ≤ (∑ p ∈ A, w p) + 9*(1+(removed P 14).card) at hi
  change (P \ A).card * A.card ≤ ∑ p ∈ P \ A, w p at ho
  have hz := slack_limit h
  have hh : 6*((P \ A).card*A.card) + 432 ≤ 820*P.card := by omega
  by_contra! n
  have h₁ : 147 ≤ (P \ A).card := n
  have h₂ : 147 ≤ A.card := hm
  have h₃ := card_sdiff_add_card_eq_card ha
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h₁
  rw [hd] at h₃ hh
  nlinarith only [hn,h₃,hh,Nat.mul_le_mul_left d h₂]

end Orchard
