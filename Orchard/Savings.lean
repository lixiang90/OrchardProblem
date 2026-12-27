module

public import Orchard.Front

/-! Sum the charges at both ends of an edge. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical
variable {P : Finset Point}
namespace Sweep
variable (W : Sweep P)

lemma cancellation : ∑ l ∈ spanned P, W.front l = ∑ l ∈ spanned P, W.back l := by
  have hd : Set.PairwiseDisjoint (↑(spanned P) : Set Flat) (fanAt P) := by
    intro l _ m _ n
    exact disjoint_left.mpr fun _ h h' => n ((mem_fanAt.mp h).1.symm.trans (mem_fanAt.mp h').1)
  unfold front back
  rw [← sum_biUnion hd,← sum_biUnion hd]
  change ∑ x ∈ germs P, W.discount x = ∑ x ∈ germs P, W.discount (W.cross x)
  symm
  apply sum_bij' (fun x _ => W.cross x) (fun x _ => W.cross x)
  · exact fun x hx => mem_germs.mpr (W.crossAt (mem_germs.mp hx))
  · exact fun x hx => mem_germs.mpr (W.crossAt (mem_germs.mp hx))
  · exact fun x _ => W.cross_cross x
  · exact fun x _ => W.cross_cross x
  · exact fun _ _ => rfl

lemma charge_local (h : Competitive P) (hn : 4 ≤ P.card) {l} (hl : l ∈ spanned P) :
    6*((atLine W.boundary l).card + (atLine W.gates l).card) +
      8*(atLine W.ends l).card + W.back l +
      12*((atLine W.links l).card + (atLine W.solo l).card) ≤
      24*mark W.rim l + 36*(atLine W.openCorners l).card +
      W.front l + 48*(atLine W.spills l).card + 28*(atLine (higher P) l).card := by
  have hi : (atLine W.solo l).card ≤ (atLine W.links l).card :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  by_cases ht : l ∈ rich P 3
  · have hh : (atLine W.links l).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,e⟩ := mem_filter.mp hx
      exact (mem_sdiff.mp (mem_fans.mp (mem_filter.mp hx).1).1).2 (by rwa [e])
    have := W.weighted_exit h hn ht
    omega
  have hr : (atLine W.boundary l).card = 0 := by
    have hv : W.ports l = ∅ := by simp [ports,ht]
    have := W.edge_fan (l := l)
    rw [hv] at this
    exact card_eq_zero.mpr (subset_empty.mp this)
  have hg : (atLine W.gates l).card ≤ (atLine W.boundary l).card :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have hb : W.back l = 0 := by
    apply sum_eq_zero
    intro x hx
    simp [discount,(mem_fanAt.mp hx).1,ht]
  by_cases ho : l ∈ rich P 2
  · have := W.ordinary_charge h hn ho
    omega
  have ha : atLine (higher P) l = fanAt P l := by
    ext y
    simp only [atLine,higher,mem_sdiff,mem_filter,mem_fans,mem_fanAt,exceptions]
    grind
  have hm : (atLine W.links l).card ≤ (fanAt P l).card := by
    apply card_le_card
    intro y hy
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    exact mem_fanAt.mpr ⟨e,by rw [← e]; exact (W.link_fan hy).2⟩
  rw [ha,card_fanAt] at *
  have := W.ends_at h hn l
  omega

lemma start_limit (h : Competitive P) (hn : 4 ≤ P.card) :
    3*((W.starts true).card+(W.starts false).card) + 8*slack P + 54 ≤ 82*P.card := by
  have hh := sum_le_sum (s := spanned P) fun _ hl => W.charge_local h hn hl
  have hb : ∀ y ∈ W.boundary, y.l ∈ spanned P :=
    fun _ hy => (mem_filter.mp (W.boundary_ports hy).1).1
  have hg : ∀ y ∈ W.gates, y.l ∈ spanned P := fun _ hy => hb _ (mem_filter.mp hy).1
  have he : ∀ y ∈ W.ends, y.l ∈ spanned P := fun _ hy => (mem_ends.mp hy).1.1
  have hu : ∀ y ∈ W.openCorners, y.l ∈ spanned P :=
    fun _ hy => (mem_germs.mp (mem_sdiff.mp (mem_sdiff.mp hy).1).1).1
  have hr : W.rim ⊆ spanned P := (filter_subset _ _).trans (filter_subset _ _)
  have hl : ∀ y ∈ W.links, y.l ∈ spanned P := fun _ hy => (W.link_fan hy).1
  have hs : ∀ y ∈ W.solo, y.l ∈ spanned P := fun _ hy => hl _ (mem_filter.mp hy).1
  have hp : ∀ y ∈ W.spills, y.l ∈ spanned P :=
    fun _ hy => (mem_rich.mp (mem_fans.mp (mem_filter.mp hy).1).1).1
  have hj : ∀ y ∈ higher P, y.l ∈ spanned P := fun _ hy =>
    (mem_sdiff.mp (mem_fans.mp (mem_sdiff.mp hy).1).1).1
  simp only [sum_add_distrib,← mul_sum,sum_mark hr,sum_line hb,sum_line hg,sum_line he,
    sum_line hu,sum_line hl,sum_line hs,sum_line hp,sum_line hj] at hh
  rw [W.cancellation] at hh
  have hi : (higher P).card + 4*N P 2 = (fans P (exceptions P)).card := by
    have hi : fans P (rich P 2) ⊆ fans P (exceptions P) := by
      intro y hy
      obtain ⟨hy,hp⟩ := mem_fans.mp hy
      exact mem_fans.mpr ⟨mem_sdiff.mpr ⟨(mem_rich.mp hy).1,fun h => by
        have := (mem_rich.mp h).2; have := (mem_rich.mp hy).2; omega⟩,hp⟩
    have := card_sdiff_add_card_eq_card hi
    have hv : (fans P (rich P 2)).card = 4*N P 2 := by
      rw [card_fans,sum_const_nat (m := 4) (fun _ h => by rw [(mem_rich.mp h).2]),mul_comm]
      rfl
    rw [hv] at this
    exact this
  have := W.horizon h hn
  have := W.rim_count
  have := large_flags h
  have := W.spill_cost
  have := W.count_starts
  have := W.all_ends hn
  have := h.exceptional_flags
  unfold slack
  omega

end Sweep

lemma Competitive.net_price (h : Competitive P) (hn : 4 ≤ P.card) (k : ℕ) (hk : 4 ≤ k) :
    ∃ T : Point → Finset CubicForm, (∀ p, ∀ F ∈ T p, ZeroAt F p) ∧
      6*(∑ p ∈ P, billAt T P k p) + (8*k+28)*slack P + (54*k) ≤ (82*k+86)*P.card := by
  obtain ⟨W⟩ := Sweep.exists_sweep P
  choose T hT hp ht using W.provide
  have hd (d) : (∑ p ∈ P, billAt (T d) P k p) + (fans P (exceptions P)).card ≤
      (k-4)*(W.starts d).card + 2*P.card+2*W.cost d := by
    unfold billAt
    rw [sum_add_distrib,← mul_sum]
    have := Nat.mul_le_mul_left k (ht d)
    have := W.omitted_sum (hT d)
    have := W.exceptional_size d
    have := h.budget
    rw [Nat.sub_mul]
    have := Nat.sub_add_cancel (Nat.mul_le_mul_right (W.starts d).card hk)
    unfold Sweep.cost
    omega
  have hc := (W.prices h hn).1
  have hs := W.start_limit h hn
  let s := (W.starts true).card+(W.starts false).card
  let w (d) := ∑ p ∈ P, billAt (T d) P k p
  have he : slack P + (fans P (exceptions P)).card = 4*P.card :=
    Nat.sub_add_cancel h.exceptional_flags
  have hv : w true + w false ≤ (k-4)*s + 138*P.card - 20*slack P - 72 := by
    have ht := hd true
    have hf := hd false
    unfold w s
    rw [mul_add]
    omega
  have hm : 3*(w true+w false) + (8*k+28)*slack P + 54*k ≤ (82*k+86)*P.card := by
    change 3*s + 8*slack P + 54 ≤ 82*P.card at hs
    have hu := Nat.mul_le_mul_left (k-4) hs
    have h₁ : 20*slack P + 72 ≤ 138*P.card := by omega
    rw [Nat.sub_sub] at hv
    have h₂ := Nat.le_sub_iff_add_le (h₁.trans (Nat.le_add_left _ ((k-4)*s))) |>.mp hv
    have h₃ := Nat.sub_add_cancel hk
    nlinarith only [h₂,hu,h₃,congrArg (· * P.card) h₃,congrArg (· * slack P) h₃]
  rcases le_total (w true) (w false) with h|h
  · refine ⟨_,hp true,?_⟩
    unfold w at *
    omega
  refine ⟨_,hp false,?_⟩
  unfold w at *
  omega

end Orchard
