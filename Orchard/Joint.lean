module

public import Orchard.Savings

/-! Charge starts and the cost of breaks together. The two occurrences
of a regular rim triple share the same bound on the number of gates. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical
variable {P : Finset Point}

namespace Sweep
variable (W : Sweep P) {l : Flat}

lemma joint_exit (h : Competitive P) (hn : 4 ≤ P.card) (ht : l ∈ rich P 3) :
    14*(atLine W.boundary l).card + 10*(atLine W.gates l).card +
      17*(atLine W.ends l).card + 2*W.back l ≤
        52*mark W.rim l + 76*(atLine W.openCorners l).card := by
  have he := W.ends_at h hn l
  rw [(mem_rich.mp ht).2] at he
  by_cases reg : W.system.Regular l
  · have hb : W.back l = 0 := by
      apply sum_eq_zero
      intro x hx
      simp [discount,(mem_fanAt.mp hx).1,reg]
    have hz : (atLine W.ends l).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hy,e⟩ := mem_filter.mp hy
      exact reg.ne e (mem_ends.mp hy).1 (mem_ends.mp hy).2
    by_cases hh : l ∈ W.rough
    · have hv : mark W.rim l = 1 := ite_eq_left (mem_filter.mpr ⟨hh,reg⟩)
      have hr := (card_le_card (W.edge_fan (l := l))).trans
        (W.rim_ports (mem_filter.mpr ⟨hh,reg⟩))
      have := W.gate_cap ht (by omega)
      omega
    have hr : (atLine W.boundary l).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hy,e⟩ := mem_filter.mp hy
      exact hh (e ▸ (W.boundary_ports hy).1)
    have := W.gate_cap ht (by omega)
    omega
  obtain ⟨y,hy,ey⟩ := W.finite_corner ht hn reg
  have hu : 0 < (atLine W.openCorners l).card := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,ey⟩⟩
  have hr : (atLine W.boundary l).card ≤ 4 := (card_le_card (W.edge_fan (l := l))).trans (by rw [← ey]; exact W.open_ports hy)
  have hg := W.gate_cap ht hr
  have hf := W.free_card ht
  obtain ⟨hj,hb⟩ := W.back_cost ht
  have hx : (atLine W.boundary l).card = 0 ∨
      (atLine W.boundary l).card + (atLine W.blocked l).card ≤ 4 := by
    by_cases h₁ : (atLine W.boundary l).Nonempty
    · by_cases h₂ : (atLine W.blocked l).Nonempty
      · exact .inr (W.blocked_exit ht hr h₂ h₁)
      rw [not_nonempty_iff_eq_empty.mp h₂,card_empty]
      omega
    exact .inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h₁))
  split_ifs at hb <;> omega

lemma joint_local (h : Competitive P) (hn : 4 ≤ P.card) (hl : l ∈ spanned P) :
    14*(atLine W.boundary l).card + 10*(atLine W.gates l).card +
      17*(atLine W.ends l).card + 2*W.back l +
      38*((atLine W.links l).card + (atLine W.solo l).card) ≤
      52*mark W.rim l + 76*(atLine W.openCorners l).card +
      2*W.front l + 28*mark (rich P 2) l + 24*mark W.surcharge l +
      124*(atLine W.spills l).card + 85*(atLine (higher P) l).card := by
  have hi : (atLine W.solo l).card ≤ (atLine W.links l).card :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  by_cases ht : l ∈ rich P 3
  · have hh : (atLine W.links l).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,e⟩ := mem_filter.mp hx
      exact (mem_sdiff.mp (mem_fans.mp (mem_filter.mp hx).1).1).2 (by rwa [e])
    have := W.joint_exit h hn ht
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
    have := W.link_four ho
    have he := W.ends_at h hn l
    rw [(mem_rich.mp ho).2] at he
    rw [show mark (rich P 2) l = 1 from ite_eq_left ho]
    by_cases hs : l ∈ W.surcharge
    · rw [show mark W.surcharge l = 1 from ite_eq_left hs]
      have := (mem_filter.mp hs).2
      by_cases hh : (atLine W.ends l).Nonempty
      · obtain ⟨x,hx⟩ := hh
        have hl : (atLine W.links l).card ≤ 1 := by
          apply card_le_one.mpr
          intro a ha b hb
          simpa using congrArg Flag.o ((W.linked_end ho ha hx).symm.trans (W.linked_end ho hb hx))
        omega
      have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hh)
      omega
    by_cases hp : (atLine W.spills l).card = 0
    · have := W.link_two h hn ho hs hp
      by_cases hh : (atLine W.ends l).Nonempty
      · have := W.ordinary_open h hn ho hh
        omega
      have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hh)
      omega
    by_cases hh : (atLine W.ends l).Nonempty
    · have := W.ordinary_open h hn ho hh
      omega
    have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hh)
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

lemma joint_limit (h : Competitive P) (hn : 4 ≤ P.card) :
    10*((W.starts true).card+(W.starts false).card) +
      4*(W.cost true+W.cost false) + 72*slack P + 324 ≤ 550*P.card := by
  have hh := sum_le_sum (s := spanned P) fun _ hl => W.joint_local h hn hl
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
  have ho : rich P 2 ⊆ spanned P := filter_subset _ _
  have hf : W.surcharge ⊆ spanned P := (filter_subset _ _).trans ho
  simp only [sum_add_distrib,← mul_sum,sum_mark ho,sum_mark hf,sum_mark hr,sum_line hb,sum_line hg,sum_line he,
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
  have := W.charged_rough hn
  have := W.few_breaks
  have := W.isolated_limit hn
  have := W.cost_sum
  unfold slack
  unfold N at *
  omega

end Sweep

lemma Competitive.nine_price (h : Competitive P) (hn : 4 ≤ P.card) :
    ∃ T : Point → Finset CubicForm, (∀ p, ∀ F ∈ T p, ZeroAt F p) ∧
      6*(∑ p ∈ P, billAt T P 9 p) + 100*slack P + 486 ≤ 813*P.card := by
  obtain ⟨W⟩ := Sweep.exists_sweep P
  choose T hT hp ht using W.provide
  let k := 9
  have hk : 4 ≤ k := by decide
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
  have := W.joint_limit h hn
  have := hd true
  have := hd false
  have := h.exceptional_flags
  dsimp only [k] at *
  unfold slack at *
  rcases le_total (∑ p ∈ P, billAt (T true) P 9 p) (∑ p ∈ P, billAt (T false) P 9 p) with h|h
  · exact ⟨_,hp true,by omega⟩
  exact ⟨_,hp false,by omega⟩

end Orchard
