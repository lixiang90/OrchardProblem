module
public import Orchard.Refine
public import Orchard.GroupLaw
public import Orchard.Cosets

/-!
# Explicit covers for the orchard problem

Independent of the ported upper bound at 875.
The proofs through exact_maximum use the joint sweep estimate at several
prices. The local form of the trimming argument here uses 18 instead of 20.
Theorems fifteen and sixteen concern pointwise covers, with a common
anchor required only in the latter. Both include the extremal case.

The final section tests *implications* of inequalities described in
https://github.com/ky-reflection/orchard-problem/blob/v1.1.0/docs/formalization/REVERSE.md
No source from that project is imported here.
-/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical
variable {P : Finset Point} {T : Point → Finset CubicForm} {p : Point} {b : ℕ}

/-- Both orientations come from one sweep. Price a cubic at 9 plus a surcharge. -/
lemma Competitive.joint_price (h : Competitive P) (hn : 4 ≤ P.card) (a : ℕ) :
    ∃ T : Point → Finset CubicForm, (∀ p, ∀ F ∈ T p, ZeroAt F p) ∧
      6*(∑ p ∈ P, billAt T P (a+9) p) + (8*a+102)*slack P + (54*a+486) ≤
        (82*a+813)*P.card := by
  obtain ⟨W⟩ := Sweep.exists_sweep P
  choose T hT hp ht using W.provide
  let w (d) := ∑ p ∈ P, billAt (T d) P (a+9) p
  have hd (d) : w d + (fans P (exceptions P)).card ≤
      (a+5)*(W.starts d).card + 2*P.card+2*W.cost d := by
    unfold w billAt
    rw [sum_add_distrib,← mul_sum]
    have hs := Nat.mul_le_mul_left (a+9) (ht d)
    have := W.omitted_sum (hT d)
    have := W.exceptional_size d
    have := h.budget
    unfold Sweep.cost
    simp only [add_mul] at hs ⊢
    omega
  have hw : 3*(w true+w false) + (8*a+102)*slack P + (54*a+486) ≤
      (82*a+813)*P.card := by
    have hj := W.joint_limit h hn
    have hs := Nat.mul_le_mul_left a (W.start_limit h hn)
    have he : slack P + (fans P (exceptions P)).card = 4*P.card :=
      Nat.sub_add_cancel h.exceptional_flags
    have hp := hd true
    have hm := hd false
    simp only [add_mul,mul_add,← mul_assoc] at hp hm hs ⊢
    nlinarith only [he,hj,hs,hp,hm]
  rcases le_total (w true) (w false) with ht|ht
  · refine ⟨T true,hp true,?_⟩
    unfold w at hw ht
    linarith only [hw,ht]
  refine ⟨T false,hp false,?_⟩
  unfold w at hw ht
  linarith only [hw,ht]

namespace Cover1776

lemma slack_limit (h : Competitive P) : 34*(removed P 18).card ≤ slack P := by
  have hh (l) (hl : l ∈ exceptions P) : 2*(onLine P l).card +
      (if 18 < (onLine P l).card then 34*(onLine P l).card else 0) ≤ 2*weight P l := by
    have h₁ := Sweep.size (mem_sdiff.mp hl).1
    rw [weight,offDiag_card]
    split
    · rename_i h₂
      have := Nat.mul_le_mul_right (onLine P l).card (show 19 ≤ (onLine P l).card from h₂)
      omega
    have := Nat.mul_le_mul_right (onLine P l).card h₁
    omega
  have hv := sum_le_sum hh
  rw [sum_add_distrib,← card_fans,← sum_filter,← mul_sum,← mul_sum] at hv
  have hd : (removed P 18).card ≤ ∑ l ∈ LongLines P 18, (onLine P l).card := card_biUnion_le
  unfold slack
  unfold LongLines at hd
  have := h.budget
  omega

lemma off_center_limit (hb : 133 ≤ b) (hc : ∀ F : CubicForm, F.irred →
    (onCubic P F).card ≤ b+1) (hq : ∀ D : Conic, (onConic P D).card ≤ 115)
    (hp : p ∈ P) (F : CubicForm) (hz : ZeroAt F p) :
    ((onCubic (trimmed P 18) F).erase p).card ≤ b := by
  let S := trimmed P 18
  have ht (l) (hl : IsLine l) : (onLine S l).card ≤ 18 := trimmed_limit (by decide) hl
  rcases cubic_classify F with h|⟨l,D,hl,he⟩|⟨l,m,j,hl,hm,hj,he⟩
  · have hs : (onCubic S F).erase p ⊆ (onCubic P F).erase p := by
      intro x hx
      obtain ⟨ne,hh⟩ := mem_erase.mp hx
      exact mem_erase.mpr ⟨ne,mem_filter.mpr
        ⟨(mem_sdiff.mp (mem_filter.mp hh).1).1,(mem_filter.mp hh).2⟩⟩
    apply (card_le_card hs).trans
    have hm : p ∈ onCubic P F := mem_filter.mpr ⟨hp,hz⟩
    rw [card_erase_of_mem hm]
    have := hc F h
    omega
  · have hs : (onCubic S F).erase p ⊆ onLine S l ∪ onConic P D := by
      intro x hx
      obtain ⟨hp,hx⟩ := mem_filter.mp (mem_erase.mp hx).2
      rcases he x hx with h|h
      · exact mem_union_left _ (mem_onLine.mpr ⟨hp,h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
    exact (card_le_card hs).trans ((card_union_le _ _).trans
      (by have := ht l hl; have := hq D; omega))
  have hs : (onCubic S F).erase p ⊆ onLine S l ∪ onLine S m ∪ onLine S j := by
    intro x hx
    obtain ⟨hp,hx⟩ := mem_filter.mp (mem_erase.mp hx).2
    rcases he x hx with h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_onLine.mpr ⟨hp,h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_onLine.mpr ⟨hp,h⟩))
    exact mem_union_right _ (mem_onLine.mpr ⟨hp,h⟩)
  apply (card_le_card hs).trans
  have := card_union_le (onLine S l) (onLine S m)
  have := card_union_le (onLine S l ∪ onLine S m) (onLine S j)
  have := ht l hl
  have := ht m hm
  have := ht j hj
  omega

lemma point_cost (hb : 133 ≤ b) (hc : ∀ F : CubicForm, F.irred →
    (onCubic P F).card ≤ b+1) (hq : ∀ D : Conic, (onConic P D).card ≤ 115)
    (hp : p ∈ P) (ht : ∀ F ∈ T p, ZeroAt F p) :
    P.card ≤ b*(T p).card + (omitted P T p).card + 1 + (removed P 18).card := by
  let B (F : CubicForm) := (onCubic (trimmed P 18) F).erase p
  let Y := (T p).biUnion B
  have he : Y.card ≤ b*(T p).card := card_biUnion_le.trans
    ((sum_le_card_nsmul _ _ b (fun F hF => off_center_limit hb hc hq hp F
      (ht F hF))).trans (by simp [mul_comm]))
  have hs : (trimmed P 18).erase p ⊆ Y ∪ omitted P T p := by
    intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    by_cases h : x ∈ (T p).biUnion (onCubic P)
    · obtain ⟨F,hF,hh⟩ := mem_biUnion.mp h
      exact mem_union_left _ (mem_biUnion.mpr ⟨F,hF,mem_erase.mpr
        ⟨hne,mem_filter.mpr ⟨hx,(mem_filter.mp hh).2⟩⟩⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne,(mem_sdiff.mp hx).1⟩,h⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  have h₁ : P.card ≤ (trimmed P 18).card + (removed P 18).card := card_le_card_sdiff_add_card
  have h₂ : (trimmed P 18).card ≤ ((trimmed P 18).erase p).card + 1 := by
    by_cases h : p ∈ trimmed P 18
    · rw [card_erase_add_one h]
    rw [erase_eq_of_notMem h]
    omega
  omega

lemma big_component (h : Competitive P) (hn : 1776 ≤ P.card) :
    ∃ F : CubicForm, F.irred ∧ 135 ≤ (onCubic P F).card := by
  by_contra! no
  have hc (F : CubicForm) (hf : F.irred) : (onCubic P F).card ≤ 133+1 :=
    Nat.le_of_lt_succ (no F hf)
  have hq := conic_115 h (by omega)
  have hz : P.card ≤ 2070 := by
    obtain ⟨T,ht,hw⟩ := h.net_price (by omega) 133 (by decide)
    have hh := sum_le_sum (s := P) fun p hp =>
      point_cost (by decide) hc hq hp (ht p)
    unfold billAt at hw
    simp only [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at hh hw
    have ht₀ : P.card ≤ 1833 + (removed P 18).card := by
      by_contra! hn'
      have ht' := Nat.mul_le_mul_left P.card hn'
      rw [Nat.mul_succ,mul_add] at ht'
      omega
    have := removed_limit h 18
    omega
  obtain ⟨T,ht,hw⟩ := h.net_price (by omega) 43 (by decide)
  have hh (p) (hp : p ∈ P) : 602 ≤ billAt T P 43 p + (removed P 18).card := by
    have := point_cost (by decide) hc hq hp (ht p)
    unfold billAt
    by_cases ht : 14 ≤ (T p).card <;> omega
  have hv := sum_le_sum hh
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hv
  have := Nat.mul_le_mul_right (removed P 18).card hz
  have := slack_limit h
  omega

lemma inside_cost {F : CubicForm} (h : Competitive P) (hn : 1776 ≤ P.card)
    (ht : ∀ p, ∀ G ∈ T p, ZeroAt G p) (hm : 135 ≤ (onCubic P F).card)
    (hmax : ∀ G : CubicForm, G.irred → (onCubic P G).card ≤ (onCubic P F).card) :
    9*P.card ≤ (∑ p ∈ onCubic P F, (9*(T p).card + (omitted P T p).card)) +
      9*(1+(removed P 18).card) := by
  let A := onCubic P F
  have localBound (p) (hp : p ∈ A) : 9*P.card ≤
      A.card * (9*(T p).card + (omitted P T p).card) + 9*(1+(removed P 18).card) := by
    have hh := point_cost (b := A.card) ((by decide : 133 ≤ 135).trans hm) (fun G hg => (hmax G hg).trans
      (Nat.le_succ _)) (conic_115 h (by omega)) (mem_filter.mp hp).1 (ht p)
    have hh' : 9 ≤ A.card := (by decide : 9 ≤ 135).trans hm
    nlinarith only [hh,Nat.mul_le_mul_right (omitted P T p).card hh']
  have hv := sum_le_sum localBound
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,← mul_add] at hv
  exact le_of_mul_le_mul_left hv (show 0 < A.card from (by decide : 0 < 135).trans_le hm)

lemma balance {F : CubicForm} (h : Competitive P) (hn : 1776 ≤ P.card)
    (hf : F.irred) (hm : 135 ≤ (onCubic P F).card)
    (hmax : ∀ G : CubicForm, G.irred → (onCubic P G).card ≤ (onCubic P F).card) :
    6*((P \ onCubic P F).card*(onCubic P F).card) + 3346*(removed P 18).card + 432 ≤
      759*P.card := by
  obtain ⟨T,ht,hw⟩ := h.nine_price (by omega)
  have hi := inside_cost h hn ht hm hmax
  let A := onCubic P F
  let w (p) := 9*(T p).card + (omitted P T p).card
  have ha : A ⊆ P := filter_subset _ _
  have ho := sum_le_sum (s := P \ A) (fun p hp => external_cost hf hp (ht p))
  rw [sum_const,smul_eq_mul] at ho
  have he := sum_sdiff ha (f := w)
  change 6*(∑ p ∈ P, w p) + 100*slack P + 486 ≤ 813*P.card at hw
  change 9*P.card ≤ (∑ p ∈ A, w p) + 9*(1+(removed P 18).card) at hi
  change (P \ A).card * A.card ≤ ∑ p ∈ P \ A, w p at ho
  have hz := slack_limit h
  change 6*((P \ A).card*A.card) + 3346*(removed P 18).card + 432 ≤ 759*P.card
  omega

/-- Use two different lower bounds on the same price, according to the
location of the centre. -/
lemma split_price {F : CubicForm} (h : Competitive P) (hn : 1776 ≤ P.card)
    (hf : F.irred) (hmax : ∀ G : CubicForm, G.irred → (onCubic P G).card ≤ (onCubic P F).card)
    (hz : (removed P 18).card = 0) {v : ℕ} (hv : (onCubic P F).card = v)
    (b a i o : ℕ) (hb : 133 ≤ b) (hvb : v ≤ b+1)
    (hi : ∀ s q : ℕ, 1776 ≤ b*s+q+1 → i ≤ (a+9)*s+q)
    (ho : ∀ s q : ℕ, 1776 ≤ b*s+q+1 → v ≤ 9*s+q → o ≤ (a+9)*s+q) :
    6*((P \ onCubic P F).card*o + v*i) + (54*a+486) ≤ (82*a+813)*P.card := by
  obtain ⟨T,ht,hw⟩ := h.joint_price (by omega) a
  have hl (p) (hp : p ∈ P) : 1776 ≤ b*(T p).card + (omitted P T p).card + 1 := by
    have := point_cost hb (fun G hg => (hmax G hg).trans (hv.le.trans hvb))
      (conic_115 h ((by decide : 1750 ≤ 1776).trans hn)) hp (ht p)
    rw [hz,add_zero] at this
    exact hn.trans this
  have hi' := sum_le_sum (s := onCubic P F) fun p hp =>
    hi _ _ (hl p (mem_filter.mp hp).1)
  have ho' := sum_le_sum (s := P \ onCubic P F) fun p hp =>
    ho _ _ (hl p (mem_sdiff.mp hp).1) (hv.ge.trans (external_cost hf hp (ht p)))
  rw [sum_const,smul_eq_mul,hv] at hi'
  rw [sum_const,smul_eq_mul] at ho'
  have he := sum_sdiff (show onCubic P F ⊆ P from filter_subset _ _)
    (f := billAt T P (a+9))
  have hcost := Nat.add_le_add ho' hi'
  unfold billAt at he hw
  rw [he] at hcost
  exact le_trans (Nat.add_le_add_right (le_trans (Nat.mul_le_mul_left 6 hcost)
    (Nat.le_add_right _ ((8*a+102)*slack P))) _) hw

lemma large_cubic {F : CubicForm} (h : Competitive P) (hn : 1776 ≤ P.card)
    (hf : F.irred) (hm : 135 ≤ (onCubic P F).card)
    (hmax : ∀ G : CubicForm, G.irred → (onCubic P G).card ≤ (onCubic P F).card) :
    138 ≤ (onCubic P F).card := by
  by_contra! hu
  have hc := card_sdiff_add_card_eq_card (show onCubic P F ⊆ P from filter_subset _ _)
  have hz : (removed P 18).card = 0 := by
    have h₁ := balance h hn hf hm hmax
    have h₂ := Nat.mul_le_mul_left (P \ onCubic P F).card hm
    by_contra! hnz
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hnz)
    obtain ⟨l,hl,_⟩ := mem_biUnion.mp hx
    have ht : onLine P l ⊆ removed P 18 := fun q hq => mem_biUnion.mpr ⟨l,hl,hq⟩
    have := card_le_card ht
    have := (mem_filter.mp hl).2
    omega
  have hv : (onCubic P F).card = 135 ∨ (onCubic P F).card = 136 ∨
      (onCubic P F).card = 137 := by omega
  rcases hv with hv|hv|hv
  · have := split_price h hn hf hmax hz hv 134 5 196 205 (by decide) (by decide)
      (by intro s q _; by_cases hs : s ≤ 13 <;> omega)
      (by intro s q _ _; by_cases hs : s ≤ 13 <;> omega)
    omega
  · have := split_price h hn hf hmax hz hv 135 1 140 150 (by decide) (by decide)
      (by intro s q _; by_cases hs : s ≤ 13 <;> omega)
      (by intro s q _ _; by_cases hs : s ≤ 13 <;> omega)
    omega
  · have := split_price h hn hf hmax hz hv 136 0 117 137 (by decide) (by decide)
      (by intro s q _; by_cases hs : s ≤ 12 <;> omega)
      (by intro s q _ _; omega)
    omega

theorem refined_concentration (h : Competitive P) (hn : 1776 ≤ P.card) :
    AlmostCubic P 137 := by
  obtain ⟨F,hf,hm,hmax⟩ := largest_irred (big_component h hn)
  refine ⟨F,hf,?_⟩
  have hh := balance h hn hf hm hmax
  have h₂ := large_cubic h hn hf hm hmax
  have h₃ := card_sdiff_add_card_eq_card (show onCubic P F ⊆ P from filter_subset _ _)
  by_contra! h₁
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 138 ≤ (P \ onCubic P F).card from h₁)
  rw [hd] at h₃ hh
  nlinarith only [hn,h₃,hh,Nat.mul_le_mul_left d h₂]

/-- The weighted counts come from our own two sweeps, including at equality. -/
theorem competitive_exact (hn : 1776 ≤ P.card) (ht : orchardNumber P.card ≤ N P 3) :
    CosetModel P ∧ N P 3 = orchardNumber P.card := by
  have h : Competitive P := ⟨by omega,ht⟩
  have hc := extremal_near cubic_law (refined_concentration h hn)
    ((by decide : 10*(137+1)+51 ≤ 1776).trans hn) ht
  have he := floor_lower h.1 ht
  have hh := general_bound P
  have := h.1
  exact ⟨hc,(coset_equality hc h.1).mpr (by omega)⟩

theorem orchard_from : OrchardFrom 1776 := by
  intro P hn
  rcases le_total (N P 3) (orchardNumber P.card) with ht|ht
  · exact ht
  exact (competitive_exact hn ht).2.le

theorem exact_maximum (n : ℕ) (hn : 1776 ≤ n) :
    IsGreatest {t | ∃ P : Finset (ℝ × ℝ), P.card = n ∧ N P 3 = t}
      (⌊(n : ℝ) * (n - 3) / 6⌋₊ + 1) := by
  rw [← floor_real _ ((by decide : 3 ≤ 1776).trans hn)]
  constructor
  · obtain ⟨P,hp,ht,_⟩ := attain n (by omega)
    exact ⟨P,hp,ht⟩
  · rintro t ⟨P,hp,rfl⟩
    subst n
    exact orchard_from P hn

/-- Interpolate in batches, optionally reserving a common set of anchors. -/
lemma batches {A U : Finset Point} {c k : ℕ} (ha : A.card + c ≤ 9) (hu : U.card ≤ c*k) :
    ∃ R : Finset CubicForm, R.card ≤ k ∧ (∀ F ∈ R, ∀ p ∈ A, ZeroAt F p) ∧
      ∀ q ∈ U, ∃ F ∈ R, ZeroAt F q := by
  induction k generalizing U with
  | zero =>
    have he : U = ∅ := card_eq_zero.mp (by omega)
    exact ⟨∅,by simp [he]⟩
  | succ k ih =>
    obtain ⟨V,hv,hc⟩ := exists_subset_card_eq (min_le_right c U.card)
    have h₁ := card_sdiff_add_card_eq_card hv
    rw [Nat.mul_succ] at hu
    obtain ⟨R,hr,hA,hU⟩ := ih (U := U \ V) (by omega)
    have h₂ := card_union_le A V
    obtain ⟨G,hG⟩ := Interp.nine (S := A ∪ V) (by omega)
    refine ⟨insert G R, (card_insert_le _ _).trans (Nat.succ_le_succ hr),?_,?_⟩
    · intro F hf p hp
      rcases mem_insert.mp hf with rfl|hm
      · exact hG p (mem_union_left _ hp)
      exact hA F hm p hp
    intro q hq
    by_cases hm : q ∈ V
    · exact ⟨G,mem_insert_self _ _,hG q (mem_union_right _ hm)⟩
    obtain ⟨F,hf,he⟩ := hU q (mem_sdiff.mpr ⟨hq,hm⟩)
    exact ⟨F,mem_insert_of_mem hf,he⟩

/-- A pointwise cover. Unlike CoversAt, it need not keep every pencil line intact. -/
theorem fifteen (h : Competitive P) :
    ∃ R : Finset CubicForm, R.card ≤ 15 ∧ ∀ q ∈ P, ∃ F ∈ R, ZeroAt F q := by
  by_cases hn : P.card ≤ 135
  · obtain ⟨R,hr,_,hc⟩ := batches (A := ∅) (U := P) (c := 9) (k := 15)
      (by simp) (by omega)
    exact ⟨R,hr,hc⟩
  obtain ⟨T,ht,hw⟩ := h.nine_price (by omega)
  let w := billAt T P 9
  obtain ⟨p,hp,hm⟩ := exists_min_image P w (card_pos.mp (by omega))
  have hh := sum_le_sum hm
  rw [sum_const,smul_eq_mul] at hh
  change 6*(∑ x ∈ P, w x) + 100*slack P + 486 ≤ 813*P.card at hw
  have hc : w p ≤ 135 := by
    by_contra! hu
    have := Nat.mul_le_mul_left P.card (show 136 ≤ w p from hu)
    omega
  let U := P \ (T p).biUnion (onCubic P)
  have hnz : (T p).Nonempty := by
    by_contra! he
    have h₁ := card_erase_of_mem hp
    have he' : w p = (P.erase p).card := by
      simp [w,billAt,omitted,he]
    have h₂ : P.card = 136 := by omega
    have h₃ : w p = 135 := by omega
    rw [h₃] at hh
    omega
  have he : U = omitted P T p := by
    obtain ⟨F,hF⟩ := hnz
    have hf : p ∈ (T p).biUnion (onCubic P) :=
      mem_biUnion.mpr ⟨F,hF,mem_filter.mpr ⟨hp,ht p F hF⟩⟩
    ext q
    simp only [U,omitted,mem_sdiff,mem_erase]
    grind
  unfold w billAt at hc
  obtain ⟨R,hr,_,hR⟩ := batches (A := ∅) (U := U) (c := 9) (k := 15-(T p).card)
    (by simp) (by rw [he]; omega)
  refine ⟨T p ∪ R,(card_union_le _ _).trans (by omega),?_⟩
  intro q hq
  by_cases hs : q ∈ (T p).biUnion (onCubic P)
  · obtain ⟨F,hF,hz⟩ := mem_biUnion.mp hs
    exact ⟨F,mem_union_left _ hF,(mem_filter.mp hz).2⟩
  obtain ⟨F,hF,hz⟩ := hR q (mem_sdiff.mpr ⟨hq,hs⟩)
  exact ⟨F,mem_union_right _ hF,hz⟩

/-- This deduction takes a weighted cover as input. It does not assume
that the external strip theorem is available in this project. -/
theorem anchored_of_price {k : ℕ} (hn : 2 ≤ P.card)
    (ht : ∀ p, ∀ F ∈ T p, ZeroAt F p)
    (hw : (∑ p ∈ P, billAt T P 8 p) < P.card*(8*k+1)) :
    ∃ p ∈ P, ∃ R : Finset CubicForm, R.card ≤ k ∧ (∀ F ∈ R, ZeroAt F p) ∧
      ∀ q ∈ P, ∃ F ∈ R, ZeroAt F q := by
  obtain ⟨p,hp,hm⟩ := exists_min_image P (billAt T P 8) (card_pos.mp (by omega))
  have hh := sum_le_sum hm
  rw [sum_const,smul_eq_mul] at hh
  have hc := lt_of_mul_lt_mul_left (hh.trans_lt hw) (Nat.zero_le _)
  unfold billAt at hc
  obtain ⟨R,hr,ha,hR⟩ := batches (A := {p}) (U := omitted P T p) (c := 8)
    (k := k-(T p).card) (by simp) (by omega)
  have hs (F) (hF : F ∈ T p ∪ R) : ZeroAt F p := by
    rcases mem_union.mp hF with ht'|hr'
    · exact ht p F ht'
    exact ha F hr' p (mem_singleton_self _)
  have he (q) (hq : q ∈ P.erase p) : ∃ F ∈ T p ∪ R, ZeroAt F q := by
    by_cases hm : q ∈ (T p).biUnion (onCubic P)
    · obtain ⟨F,hF,hz⟩ := mem_biUnion.mp hm
      exact ⟨F,mem_union_left _ hF,(mem_filter.mp hz).2⟩
    obtain ⟨F,hF,hz⟩ := hR q (mem_sdiff.mpr ⟨hq,hm⟩)
    exact ⟨F,mem_union_right _ hF,hz⟩
  refine ⟨p,hp,T p ∪ R,(card_union_le _ _).trans (by omega),hs,?_⟩
  intro q hq
  by_cases hnq : q = p
  · have := card_erase_of_mem hp
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (P.erase p).card by omega)
    obtain ⟨F,hF,_⟩ := he r hr
    exact ⟨F,hF,hnq.symm ▸ hs F hF⟩
  exact he q (mem_erase.mpr ⟨hnq,hq⟩)

/-- All the covering forms can share one centre, at the cost of one
additional form. No external geometric hypothesis is needed. -/
theorem sixteen (h : Competitive P) :
    ∃ p ∈ P, ∃ R : Finset CubicForm, R.card ≤ 16 ∧ (∀ F ∈ R, ZeroAt F p) ∧
      ∀ q ∈ P, ∃ F ∈ R, ZeroAt F q := by
  have hn := h.1
  by_cases hn' : 4 ≤ P.card
  · obtain ⟨T,ht,hw⟩ := h.net_price hn' 8 (by decide)
    exact anchored_of_price (by omega) ht (by omega)
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨F,hF⟩ := Interp.nine (S := P) (by omega)
  refine ⟨p,hp,{F},by simp,?_,fun q hq => ⟨F,mem_singleton_self _,hF q hq⟩⟩
  intro G hG
  rw [mem_singleton.mp hG]
  exact hF p hp

/-- If the external weighted budget is supplied for the local definition
of omissions, its pointwise consequence uses 12 cubics, or 11 below 648. -/
theorem external_cover_test (hn : 12 ≤ P.card)
    (ht : ∀ p, ∀ F ∈ T p, ZeroAt F p)
    (hw : (∑ p ∈ P, billAt T P 8 p) + 648 ≤ 90 * P.card) :
    ∃ p ∈ P, ∃ R : Finset CubicForm, R.card ≤ (if P.card < 648 then 11 else 12) ∧
      (∀ F ∈ R, ZeroAt F p) ∧ ∀ q ∈ P, ∃ F ∈ R, ZeroAt F q := by
  apply anchored_of_price (T := T) (by omega) ht
  split <;> omega

/-! Small finite test of the reverse strip estimates in REVERSE.md.
All divisions below are integer floors. -/
namespace ReverseTest

def score (m : ℕ) : ℕ := min m 34 - 23

def second (u i : ℕ) : ℕ :=
  min 22 (max (score ((3*i+2*u-1)/2)) ((6*i+3*u+1)/2-46))

def third (u i : ℕ) : ℕ := score (i+u) + score ((i+2*u-1)/2)

def reverseSum (m : ℕ) : ℕ :=
  let u := 101-2*m
  if m ≤ u then 22*m else
    let indices := List.range (m-2)
    let a := (m-2)*(11+score ((m+u)/2))
    let b := indices.foldl (fun s i => s + second u (i+1)) 0
    let c := indices.foldl (fun s i => s + third u (i+1)) 0
    min (22*m) (44 + max a (max b c))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem allowance :
    (∀ m : Fin 38, 5 ≤ m.val → 54*m.val ≤ 1277 + (2*m.val-8)*score m.val) ∧
    (∀ m : Fin 49, 5 ≤ m.val →
      32*m.val + reverseSum m.val ≤ 1277 + (2*m.val-8)*score m.val) ∧
    32*47 + reverseSum 47 = 1277 + (2*47-8)*score 47 := by
  decide +kernel

end ReverseTest

/-- Independent arithmetic check of the two inequalities in the public
875 argument. Neither geometric inequality is asserted here. -/
theorem reverse_gap {n H D J : ℤ} (hn : 875 ≤ n) (hh : 0 ≤ H) (hj : 0 ≤ J)
    (hd : D ≤ n - 4) (hb : J + 288 + 90*H ≤ 90*D)
    (hr : 128*(n-H)*(n-1) + 2122*D ≤ 1277*J) : False := by
  have h₀ : 0 ≤ 128*(n-H)-936 := by omega
  have ht := mul_nonneg (sub_nonneg.mpr hn) h₀
  linarith only [hh,hd,hb,hr,ht]

end Cover1776
end Orchard
