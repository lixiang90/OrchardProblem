module

public import Orchard.Square
public import Orchard.Edges

/-! Charge extra neighbours of a double crossing to either an open corner
there or a direct edge to a crossing of multiplicity at least four. -/
@[expose] public section
noncomputable section
namespace Orchard.Sweep
open Finset
open scoped Classical
variable {P : Finset Point} (W : Sweep P) {x : Flag} {l : Flat}

def higher (P : Finset Point) := fans P (exceptions P) \ fans P (rich P 2)
def spills := (fans P (rich P 2)).filter fun y => W.cross y ∈ higher P
def surcharge := (rich P 2).filter fun l =>
  0 < (atLine W.openCorners l).card ∧ (atLine W.ends l).card ≤ 1

lemma spill_cost : W.spills.card + 4*N P 2 ≤ (fans P (exceptions P)).card := by
  have hi : W.spills.card ≤ (higher P).card :=
    card_le_card_of_injOn W.cross (fun _ h => (mem_filter.mp h).2) W.cross_inj.injOn
  have hB : fans P (rich P 2) ⊆ fans P (exceptions P) := by
    intro y hy
    obtain ⟨he,hp⟩ := mem_fans.mp hy
    obtain ⟨hl,hc⟩ := mem_rich.mp he
    exact mem_fans.mpr ⟨mem_sdiff.mpr ⟨hl,fun h => by have := (mem_rich.mp h).2; omega⟩,hp⟩
  have h₃ : (fans P (rich P 2)).card = 4*N P 2 := by
    rw [card_fans,sum_const_nat (m := 4) (fun l hl => by rw [(mem_rich.mp hl).2]),mul_comm]
    rfl
  rw [← h₃]
  exact (Nat.add_le_add_right hi _).trans (card_sdiff_add_card_eq_card hB).le

lemma link_fan (hy : x ∈ W.links) : Flag.At P x := by
  obtain ⟨he,hp⟩ := mem_fans.mp (mem_filter.mp hy).1
  exact ⟨(mem_sdiff.mp he).1,hp⟩

lemma link_four (ht : l ∈ rich P 2) :
    (atLine W.links l).card + (atLine W.solo l).card ≤ 4 := by
  have hi : (atLine W.solo l).card ≤ (fanAt P l \ atLine W.links l).card := by
    apply card_le_card_of_injOn Flag.o
    · intro y hy
      obtain ⟨hs,e⟩ := mem_filter.mp hy
      obtain ⟨hl,h₁⟩ := mem_filter.mp hs
      have ha := W.link_fan hl
      refine mem_sdiff.mpr ⟨mem_fanAt.mpr ⟨e,by rw [← e]; exact ha.2⟩,?_⟩
      intro h
      exact W.opposite_obstruction ha (by rwa [e]) (mem_filter.mp hl).2 h₁
        (mem_filter.mp (mem_filter.mp h).1).2
    intro y _ z _ he
    simpa using congrArg Flag.o he
  have h₁ : atLine W.links l ⊆ fanAt P l := by
    intro y hy
    obtain ⟨hh,e⟩ := mem_filter.mp hy
    exact mem_fanAt.mpr ⟨e,by rw [← e]; exact (W.link_fan hh).2⟩
  have := card_sdiff_add_card_eq_card h₁
  rw [card_fanAt,(mem_rich.mp ht).2] at this
  omega

lemma solo_ends (ht : l ∈ rich P 2) (hx : x ∈ atLine W.solo l) :
    (atLine W.ends l).card ≤ 1 := by
  obtain ⟨hs,e⟩ := mem_filter.mp hx
  subst l
  obtain ⟨hl,hs⟩ := mem_filter.mp hs
  have ha := W.link_fan hl
  have hr := (mem_filter.mp hl).2
  have hb := W.crossAt ha
  have hv : (W.T x.o).l ∈ rich P 3 := by
    rw [← (W.flank ha ht hr).2,rot_l]
    exact by_contra fun n => W.rot_ne hb (hs _ (W.rotAt hb) rfl n).symm
  have hu : (W.T x).l ∈ rich P 3 := by
    rw [← W.rot_l (W.T x),(W.flank ha ht hr).1]
    by_contra hn
    have he := hs _ (W.rotAt (W.rotAt hb)).o' rfl hn
    have h₁ := congrArg W.rot he
    rw [show ∀ t, W.rot (Flag.o t) = (W.rot t).o from W.system.ro,W.rot3 hb hr.1,Flag.oo] at h₁
    exact W.rot_ne hb h₁
  have only (y) (hy : y ∈ atLine W.ends x.l) : y = x.o := by
    obtain ⟨hy',e⟩ := mem_filter.mp hy
    obtain ⟨hy',h₁⟩ := mem_ends.mp hy'
    have n : (W.cross y).l ∉ rich P 3 := by
      rw [h₁,e]
      exact fun h => by have := (mem_rich.mp h).2; have := (mem_rich.mp ht).2; omega
    rcases W.four_flags ha ht hy' e with he|he|he|he
    · exact (n (he.symm ▸ hr.1)).elim
    · exact he
    · rw [he] at n
      exact (n hu).elim
    rw [he,← show W.rot x.o = (W.rot x).o from W.system.ro x] at n
    exact (n hv).elim
  exact card_le_one.mpr (fun _ hy _ hz => (only _ hy).trans (only _ hz).symm)

lemma link_two (h : Competitive P) (hn : 4 ≤ P.card) (ht : l ∈ rich P 2)
    (hs : l ∉ W.surcharge) (hp : (atLine W.spills l).card = 0) :
    (atLine W.links l).card + (atLine W.solo l).card ≤ 2 := by
  have ha : atLine W.solo l ⊆ atLine W.links l := filter_subset_filter _ (filter_subset _ _)
  by_cases hh : 1 < (atLine W.ends l).card
  · have hz : (atLine W.solo l).card = 0 := by
      by_contra! he
      obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
      exact hh.not_ge (W.solo_ends ht hx)
    have hi : atLine W.links l ∪ atLine W.ends l ⊆ fanAt P l := by
      intro y hy
      rcases mem_union.mp hy with ha|ha
      · obtain ⟨ha,ey⟩ := mem_filter.mp ha
        exact mem_fanAt.mpr ⟨ey,by rw [← ey]; exact (W.link_fan ha).2⟩
      obtain ⟨ha,ey⟩ := mem_filter.mp ha
      exact mem_fanAt.mpr ⟨ey,by rw [← ey]; exact (mem_ends.mp ha).1.2⟩
    have hd : Disjoint (atLine W.links l) (atLine W.ends l) := by
      apply disjoint_left.mpr
      intro y hy he
      have hc := (mem_filter.mp (mem_filter.mp hy).1).2.1
      rw [(mem_ends.mp (mem_filter.mp he).1).2,(mem_filter.mp he).2] at hc
      have := (mem_rich.mp hc).2
      have := (mem_rich.mp ht).2
      omega
    have := card_le_card hi
    rw [card_union_of_disjoint hd,card_fanAt,(mem_rich.mp ht).2] at this
    omega
  have hu : ¬ 0 < (atLine W.openCorners l).card :=
    fun he => hs (mem_filter.mpr ⟨ht,he,le_of_not_gt hh⟩)
  have hi (y : Flag) (hy : Flag.At P y) (e : y.l = l) : y ∈ W.interior := by
    by_contra he
    by_cases hv : y ∈ W.ends
    · exact hu (W.ordinary_open h hn ht ⟨y,mem_filter.mpr ⟨hv,e⟩⟩)
    exact hu (card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨mem_germs.mpr hy,he⟩,hv⟩,e⟩⟩)
  have hq : W.square l := by
    intro y hy e
    refine ⟨hi y hy e,?_⟩
    by_contra he
    have h₂ : (W.cross y).l ∉ rich P 2 := fun hd =>
      W.double_gap hy (by rwa [e]) hd (fun z hz eq => hi z hz (eq.trans e))
    have hg := W.crossAt hy
    have hj : W.cross y ∈ higher P := mem_sdiff.mpr ⟨mem_fans.mpr
      ⟨mem_sdiff.mpr ⟨hg.1,he⟩,hg.2⟩,fun h => h₂ (mem_fans.mp h).1⟩
    have hx : y ∈ atLine W.spills l := mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_fans.mpr ⟨by rw [e]; exact ht,hy.2⟩,hj⟩,e⟩
    exact (card_pos.mpr ⟨_,hx⟩).ne' hp
  have hv : (atLine W.links l).card ≤ 1 := W.square_one ht hq
  exact Nat.add_le_add hv ((card_le_card ha).trans hv)

end Orchard.Sweep
