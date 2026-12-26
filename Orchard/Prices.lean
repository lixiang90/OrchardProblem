module

public import Orchard.Neighbours
public import Orchard.Charge

/-! Sum the local costs, retaining both orientations. We may minimise
a different cost in each of the two concentration arguments. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical
variable {P : Finset Point}

namespace Sweep
variable (W : Sweep P)

lemma sum_line {S : Finset Flag} (h : ∀ y ∈ S, y.l ∈ spanned P) :
    ∑ l ∈ spanned P, (atLine S l).card = S.card :=
  (card_eq_sum_card_fiberwise (show Set.MapsTo Flag.l S (spanned P) from fun _ hy => h _ hy)).symm

lemma sum_mark {S : Finset Flat} (h : S ⊆ spanned P) :
    ∑ l ∈ spanned P, mark S l = S.card := by
  unfold mark
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr h]
  simp

lemma link_charge (h : Competitive P) (hn : 4 ≤ P.card) {l} (hl : l ∈ spanned P) :
    (atLine W.links l).card + (atLine W.solo l).card + 6*mark (rich P 2) l ≤
    2*(atLine (fans P (exceptions P)) l).card + 2*mark W.surcharge l +
      2*(atLine W.spills l).card := by
  by_cases ht : l ∈ rich P 2
  · have hv : (atLine (fans P (exceptions P)) l).card = 4 := by
      have he : l ∈ exceptions P := mem_sdiff.mpr ⟨hl,fun hh =>
        by have := (mem_rich.mp ht).2; have := (mem_rich.mp hh).2; omega⟩
      have hf : atLine (fans P (exceptions P)) l = fanAt P l := by
        ext y
        simp only [atLine,mem_filter,mem_fans,mem_fanAt]
        grind
      rw [hf,card_fanAt,(mem_rich.mp ht).2]
    have ho : mark (rich P 2) l = 1 := ite_eq_left ht
    have := W.link_four ht
    by_cases hs : l ∈ W.surcharge
    · have : mark W.surcharge l = 1 := ite_eq_left hs
      omega
    by_cases he : (atLine W.spills l).card = 0
    · have := W.link_two h hn ht hs he
      omega
    omega
  have ho : mark (rich P 2) l = 0 := ite_eq_right ht
  have ha : atLine W.solo l ⊆ atLine W.links l := filter_subset_filter _ (filter_subset _ _)
  have hb : atLine W.links l ⊆ atLine (fans P (exceptions P)) l :=
    filter_subset_filter _ (filter_subset _ _)
  have := card_le_card ha
  have := card_le_card hb
  omega

lemma square_count (h : Competitive P) (hn : 4 ≤ P.card) :
    W.rim.card + 7*N P 2 ≤ 2*(fans P (exceptions P)).card + W.surcharge.card := by
  have hd : ∀ y ∈ fans P (exceptions P), y.l ∈ spanned P :=
    fun _ hy => (mem_sdiff.mp (mem_fans.mp hy).1).1
  have hl : ∀ y ∈ W.links, y.l ∈ spanned P := fun _ hy => (W.link_fan hy).1
  have hs : ∀ y ∈ W.solo, y.l ∈ spanned P := fun _ hy => hl _ (mem_filter.mp hy).1
  have hp : ∀ y ∈ W.spills, y.l ∈ spanned P :=
    fun _ hy => (mem_rich.mp (mem_fans.mp (mem_filter.mp hy).1).1).1
  have ho : rich P 2 ⊆ spanned P := filter_subset _ _
  have hf : W.surcharge ⊆ spanned P := (filter_subset _ _).trans ho
  have hh := sum_le_sum (s := spanned P) (fun _ hi => W.link_charge h hn hi)
  simp only [sum_add_distrib,← mul_sum,sum_line hl,sum_line hs,sum_line hp,
    sum_line hd,sum_mark hf,sum_mark ho] at hh
  have he := W.spill_cost
  have := W.rim_count
  unfold N at *
  omega

lemma weighted_cost (h : Competitive P) (hn : 4 ≤ P.card) {l} (hl : l ∈ spanned P) :
    let r := (atLine W.boundary l).card
    let g := (atLine W.gates l).card
    let e := (atLine W.ends l).card
    let u := (atLine W.openCorners l).card
    let v := mark W.rim l
    let a := (atLine (fans P (exceptions P)) l).card
    let o := mark (rich P 2) l
    let j := mark W.surcharge l
    r + e + 4*o + 3*j ≤ 3*v + 4*u + a ∧
      3*(r+g) + 5*e + 20*o + 12*j ≤ 12*v + 18*u + 5*a := by
  by_cases hj : l ∈ W.surcharge
  · obtain ⟨ht,hu,he⟩ := mem_filter.mp hj
    have hr : (atLine W.boundary l).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hy,hz⟩ := mem_filter.mp hy
      have hc := (mem_filter.mp (W.boundary_ports hy).2).2.1
      rw [hz] at hc
      have := (mem_rich.mp ht).2
      have := (mem_rich.mp hc).2
      omega
    have hg : atLine W.gates l ⊆ atLine W.boundary l := filter_subset_filter _ (filter_subset _ _)
    have hv : (atLine (fans P (exceptions P)) l).card = 4 := by
      have he : l ∈ exceptions P := mem_sdiff.mpr ⟨hl,fun hh =>
        by have := (mem_rich.mp ht).2; have := (mem_rich.mp hh).2; omega⟩
      have hf : atLine (fans P (exceptions P)) l = fanAt P l := by
        ext
        simp only [atLine,mem_filter,mem_fans,mem_fanAt]
        grind
      rw [hf,card_fanAt,(mem_rich.mp ht).2]
    have := card_le_card hg
    dsimp only
    rw [show mark (rich P 2) l = 1 from ite_eq_left ht,show mark W.surcharge l = 1 from ite_eq_left hj]
    omega
  dsimp only
  rw [show mark W.surcharge l = 0 from ite_eq_right hj]
  simpa only [mul_zero,add_zero] using W.edge_cost h hn hl

lemma large_flags (h : Competitive P) :
    3*(fans P (exceptions P)).card ≤ 4*P.card + 8*N P 2 := by
  have hh (l) (hl : l ∈ exceptions P) :
      3*(2*(onLine P l).card) ≤ 2*weight P l + 8*mark (rich P 2) l := by
    obtain ⟨hs,ht⟩ := mem_sdiff.mp hl
    have := size hs
    rw [weight,offDiag_card]
    by_cases h₂ : (onLine P l).card = 2
    · rw [show mark (rich P 2) l = 1 from ite_eq_left (mem_rich.mpr ⟨hs,h₂⟩),h₂]
    have h₃ : (onLine P l).card ≠ 3 := fun he => ht (mem_rich.mpr ⟨hs,he⟩)
    have := Nat.mul_le_mul_right (onLine P l).card (show 4 ≤ (onLine P l).card by omega)
    omega
  have hb := sum_le_sum hh
  have hs : rich P 2 ⊆ exceptions P := by
    intro l hl
    exact mem_sdiff.mpr ⟨(mem_rich.mp hl).1,fun he => by
      have := (mem_rich.mp hl).2; have := (mem_rich.mp he).2; omega⟩
  rw [← mul_sum,← card_fans,sum_add_distrib,← mul_sum,← mul_sum] at hb
  have he : ∑ l ∈ exceptions P, mark (rich P 2) l = N P 2 := by
    unfold mark N
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
    simp
  rw [he] at hb
  have := h.budget
  omega

lemma charged_rough (hn : 4 ≤ P.card) :
    (fans P W.rough).card + 6*W.surcharge.card ≤
      (fans P (exceptions P)).card + 6*(W.rim.card+W.openCorners.card) := by
  let A := W.openCorners.image Flag.l
  have hs : W.surcharge ⊆ A := by
    intro l hl
    obtain ⟨y,hy⟩ := card_pos.mp (mem_filter.mp hl).2.1
    exact mem_image.mpr ⟨y,mem_filter.mp hy⟩
  have he : (fans P W.rough).card ≤ (fans P (exceptions P)).card +
      6*(W.rim ∪ (A \ W.surcharge)).card := by
    apply enlarge
    intro l hl hx
    have hh : l ∈ rich P 3 := by_contra fun n => hx (mem_sdiff.mpr ⟨(mem_filter.mp hl).1,n⟩)
    refine ⟨hh,?_⟩
    rcases W.rim_or_open hn hl hh with h|h
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image.mpr h,fun h => by
      have := (mem_rich.mp (mem_filter.mp h).1).2
      have := (mem_rich.mp hh).2
      omega⟩)
  have := card_sdiff_add_card_eq_card hs
  have := card_union_le W.rim (A \ W.surcharge)
  have : A.card ≤ W.openCorners.card := card_image_le
  omega

lemma prices (h : Competitive P) (hn : 4 ≤ P.card) :
    W.cost true + W.cost false + 11*slack P + 36 ≤ 71*P.card ∧
    3*((W.starts true).card+(W.starts false).card) + 17*slack P + 54 ≤ 92*P.card := by
  have h₁ := sum_le_sum (s := spanned P) (fun _ hl => (W.weighted_cost h hn hl).1)
  have h₂ := sum_le_sum (s := spanned P) (fun _ hl => (W.weighted_cost h hn hl).2)
  have hb : ∀ y ∈ W.boundary, y.l ∈ spanned P :=
    fun _ hy => (mem_filter.mp (W.boundary_ports hy).1).1
  have hg : ∀ y ∈ W.gates, y.l ∈ spanned P := fun _ hy => hb _ (mem_filter.mp hy).1
  have he : ∀ y ∈ W.ends, y.l ∈ spanned P := fun _ hy => (mem_ends.mp hy).1.1
  have hu : ∀ y ∈ W.openCorners, y.l ∈ spanned P :=
    fun _ hy => (mem_germs.mp (mem_sdiff.mp (mem_sdiff.mp hy).1).1).1
  have hd : ∀ y ∈ fans P (exceptions P), y.l ∈ spanned P :=
    fun _ hy => (mem_sdiff.mp (mem_fans.mp hy).1).1
  have hr : W.rim ⊆ spanned P := (filter_subset _ _).trans (filter_subset _ _)
  have ho : rich P 2 ⊆ spanned P := filter_subset _ _
  have hf : W.surcharge ⊆ spanned P := (filter_subset _ _).trans ho
  simp only [sum_add_distrib,← mul_sum,sum_mark hf,sum_line hb,sum_line hg,sum_line he,
    sum_line hu,sum_line hd,sum_mark hr,sum_mark ho] at h₁ h₂
  have hv := W.horizon h hn
  have hw := W.square_count h hn
  have hz := large_flags h
  have hx := h.ordinary
  unfold N at hv hw hx hz
  have := W.count_starts
  have := W.all_ends hn
  have := W.charged_rough hn
  have := W.few_breaks
  have := W.isolated_limit hn
  have := W.cost_sum
  have := h.exceptional_flags
  unfold slack
  omega

end Sweep

lemma Competitive.cover19 (h : Competitive P) (hn : 4 ≤ P.card) : CoverBudget P 19 := by
  obtain ⟨W⟩ := Sweep.exists_sweep P
  have hh := (W.prices h hn).1
  obtain ⟨d,hd⟩ : ∃ d, W.cost d ≤ 36*P.card := by
    by_cases H : W.cost true ≤ 36*P.card
    · exact ⟨true,H⟩
    exact ⟨false,by omega⟩
  obtain ⟨T,ht,hb⟩ := W.packed d
  exact ⟨T,ht,by omega⟩

def billAt (T : Point → Finset CubicForm) (P : Finset Point) (k : ℕ) (p : Point) :=
  k*(T p).card + (omitted P T p).card

lemma Competitive.price (h : Competitive P) (hn : 4 ≤ P.card) (k : ℕ) (hk : 4 ≤ k) :
    ∃ T : Point → Finset CubicForm, (∀ p, ∀ F ∈ T p, ZeroAt F p) ∧
      6*(∑ p ∈ P, billAt T P k p) + (17*k-8)*slack P + (54*k) ≤ (92*k+46)*P.card := by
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
  obtain ⟨hc,hs⟩ := W.prices h hn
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
  have hm : 3*(w true+w false) + (17*k-8)*slack P + 54*k ≤ (92*k+46)*P.card := by
    change 3*s + 17*slack P + 54 ≤ 92*P.card at hs
    have hu := Nat.mul_le_mul_left (k-4) hs
    have h₁ : 20*slack P + 72 ≤ 138*P.card := by omega
    rw [Nat.sub_sub] at hv
    have h₂ := Nat.le_sub_iff_add_le (h₁.trans (Nat.le_add_left _ ((k-4)*s))) |>.mp hv
    have h₃ := Nat.sub_add_cancel hk
    have h₄ := Nat.sub_add_cancel (show 8 ≤ 17*k by omega)
    nlinarith only [h₂,hu,h₃,congrArg (· * P.card) h₃,congrArg (· * slack P) h₃,
      congrArg (· * slack P) h₄]
  rcases le_total (w true) (w false) with h|h
  · refine ⟨_,hp true,?_⟩
    unfold w at *
    omega
  refine ⟨_,hp false,?_⟩
  unfold w at *
  omega

end Orchard
