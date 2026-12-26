module

public import Orchard.Isolated
public import Orchard.Pack

/-! Count both ends of a run. Long gaps are covered in pairs, while
one-step gaps are charged to a non-triangular corner. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical
variable {P : Finset Point}

namespace Sweep
variable (W : Sweep P) {x : Flag}

lemma nextAt (hx : Flag.At P x) : Flag.At P (W.system.next x) := (W.crossAt hx).o'
lemma prevAt (hx : Flag.At P x) : Flag.At P (W.system.prev x) := W.crossAt hx.o'

lemma both_count :
    (W.breaks.filter fun x => ¬W.usable (W.system.next x)).card =
      (W.breaks.filter fun x => ¬W.usable (W.system.prev x)).card := by
  apply card_bij (fun x _ => W.system.next x)
  · intro x hx
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    obtain ⟨hg,hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_germs.mpr (W.nextAt (mem_germs.mp hg)),hn⟩,
      by rw [Rotation.prev_next]; exact hb⟩
  · intro x _ y _ he
    simpa using congrArg W.system.prev he
  intro x hx
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  obtain ⟨hg,hb⟩ := mem_filter.mp hx
  exact ⟨_,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_germs.mpr (W.prevAt (mem_germs.mp hg)),hn⟩,
    by rw [Rotation.next_prev]; exact hb⟩,W.system.next_prev x⟩

def cost (d : Bool) := 2*(W.starts d).card + (W.middle d).card

lemma cost_sum : W.cost true + W.cost false = W.breaks.card + W.isolated.card := by
  let A (x) := W.usable (W.system.next x)
  let B (x) := W.usable (W.system.prev x)
  let F := W.breaks.filter A
  let G := W.breaks.filter B
  let H := W.breaks.filter fun x => ¬A x ∧ ¬B x
  have h₁ : F.card = G.card := by
    have hh := W.both_count
    have h := card_filter_add_card_filter_not (s := W.breaks) A
    have g := card_filter_add_card_filter_not (s := W.breaks) B
    unfold F G A B at *
    omega
  have h₂ : W.isolated = F ∩ G := by
    ext
    simp [isolated,F,G,A,B]
    tauto
  have h₃ : H = W.breaks \ (F ∪ G) := by
    ext
    simp [H,F,G]
    tauto
  have h₄ : (W.starts true).card + (W.starts false).card = F.card := by
    simpa only [starts,stops,F,A,filter_filter,and_comm,Bool.not_eq_true] using
      (card_filter_add_card_filter_not (s := F) (fun x => x.dir = true))
  have h₅ : (W.middle true).card + (W.middle false).card = H.card := by
    simpa only [middle,stops,H,A,B,filter_filter,and_comm,Bool.not_eq_true] using
      (card_filter_add_card_filter_not (s := H) (fun x => x.dir = true))
  have h₆ := card_union_add_card_inter F G
  have h₇ := card_sdiff_add_card_eq_card (show F ∪ G ⊆ W.breaks from
    union_subset (filter_subset _ _) (filter_subset _ _))
  rw [← h₂] at h₆
  rw [← h₃] at h₇
  unfold cost
  omega

lemma cheap_direction (h : Competitive P) (hn : 4 ≤ P.card) :
    ∃ d, W.cost d ≤ 36*P.card + 5*(fans P (exceptions P)).card := by
  have := h.rough_flags W hn
  have := W.boundary_limit h hn
  have := W.few_breaks
  have := W.isolated_limit hn
  have := h.open_bound W
  have := W.cost_sum
  by_cases hd : W.cost true ≤ 36*P.card + 5*(fans P (exceptions P)).card
  · exact ⟨true,hd⟩
  exact ⟨false,by omega⟩

lemma next_dir {d : Bool} (h : W.usable x) (hd : x.dir = d) :
    (W.system.next x).dir = d := by
  have ne : (W.cross x).l ≠ x.l := h.1.2.1.ne rfl h.1.1
  change (!(W.cross x).dir) = d
  rw [cross_dir ne,hd,Bool.not_not]

lemma run_or_middle {T : Point → Finset CubicForm} {d : Bool} (hT : W.Provides d T)
    {p q} (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q) :
    Flag.mk (joinPair (p,q)) p d ∈ W.middle d ∨
    ∃ F ∈ T p, ∀ z ∈ onLine P (joinPair (p,q)), ZeroAt F z := by
  let x := Flag.mk (joinPair (p,q)) p d
  have ha : Flag.At P x := ⟨join_mem hp hq ne,mem_onLine.mpr
    ⟨hp,left_mem_affineSpan_pair _ _ _⟩⟩
  by_cases hs : W.usable x
  · obtain ⟨F,hF,h⟩ := W.traceRun hT x hs rfl
    exact Or.inr ⟨F,hF,h.covers hs.1⟩
  have hx : x ∈ W.stops d := W.mem_stops.mpr ⟨ha,hs,rfl⟩
  by_cases h₁ : W.usable (W.system.next x)
  · obtain ⟨F,hF,h⟩ := hT x (mem_filter.mpr ⟨hx,h₁⟩)
    exact Or.inr ⟨F,hF,W.before h h₁⟩
  by_cases h₂ : W.usable (W.system.prev x)
  · have hd : (W.system.prev x).dir = d := by
      have hh := W.next_dir h₂ rfl
      rw [Rotation.next_prev] at hh
      exact hh.symm
    obtain ⟨F,hF,h⟩ := W.traceRun hT _ h₂ hd
    have he := W.after h h₂
    rw [Rotation.next_prev] at he
    rw [Rotation.prev_p] at hF
    exact Or.inr ⟨F,hF,he⟩
  exact Or.inl (mem_filter.mpr ⟨hx,h₁,h₂⟩)

lemma packed (d : Bool) : ∃ T : Point → Finset CubicForm, (∀ p ∈ P, CoversAt P p (T p)) ∧
    2*(∑ p ∈ P, (T p).card) ≤ W.cost d + P.card := by
  obtain ⟨T,hT,_,ht⟩ := W.provide d
  have hm : W.middle d ⊆ germs P :=
    fun _ h => mem_germs.mpr (W.mem_stops.mp (mem_filter.mp h).1).1
  obtain ⟨V,hV,hv⟩ := pack_by_point _ hm
  refine ⟨fun p => T p ∪ V p,?_,?_⟩
  · intro p hp q hq ne
    rcases W.run_or_middle hT hp hq ne with hx|⟨F,hF,h⟩
    · obtain ⟨F,hF,h⟩ := hv _ hx
      exact ⟨F,mem_union_right _ hF,h⟩
    exact ⟨F,mem_union_left _ hF,h⟩
  have hu := sum_le_sum (s := P) (fun p _ => card_union_le (T p) (V p))
  rw [sum_add_distrib] at hu
  change 2*(∑ p ∈ P, (T p ∪ V p).card) ≤ W.cost d + P.card
  unfold cost
  omega

end Sweep

theorem Competitive.cover (h : Competitive P) (hn : 4 ≤ P.card) : CoverBudget P 29 := by
  obtain ⟨W⟩ := Sweep.exists_sweep P
  obtain ⟨d,hd⟩ := W.cheap_direction h hn
  obtain ⟨T,hT,ht⟩ := W.packed d
  have := h.exceptional_flags
  exact ⟨T,hT,by omega⟩

end Orchard
