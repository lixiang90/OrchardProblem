module

public import Orchard.Boundary

/-! In a competitive set only the two patches used by the propagation
step need to be checked. One cubic pays for both a break and the next run. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical

variable {P : Finset Point}

def CoverBudget (P : Finset Point) (k : ℕ) : Prop :=
  ∃ T : Point → Finset CubicForm, (∀ p ∈ P, CoversAt P p (T p)) ∧
    ∑ p ∈ P, (T p).card ≤ k * P.card

namespace Sweep
variable (W : Sweep P) {x : Flag}

def usable (x : Flag) := W.system.Ready x ∧ W.system.Ready (W.system.above x)
def breaks := (germs P).filter fun x => ¬ W.usable x
def stops (d : Bool) := W.breaks.filter fun x => x.dir = d

lemma mem_stops {d} : x ∈ W.stops d ↔ Flag.At P x ∧ ¬ W.usable x ∧ x.dir = d := by
  simp [stops,breaks,and_assoc]

lemma aboveAt (hx : Flag.At P x) : Flag.At P (W.system.above x) :=
  W.rotAt (W.rotAt (W.crossAt (W.rotAt hx)))

lemma few_breaks : W.breaks.card ≤ (fans P W.rough).card + W.boundary.card := by
  let B := (germs P).filter fun x => W.T x ∈ W.boundary
  have hb : B.card ≤ W.boundary.card := card_le_card_of_injOn W.T
    (fun _ hx => (mem_filter.mp hx).2) (fun _ hx _ hy => Tinj
      (mem_germs.mp (mem_filter.mp hx).1) (mem_germs.mp (mem_filter.mp hy).1))
  have hs : W.breaks ⊆ fans P W.rough ∪ B := by
    intro x hx
    obtain ⟨hx,n⟩ := mem_filter.mp hx
    have ha := mem_germs.mp hx
    have hu := W.aboveAt ha
    by_cases he : W.system.Patch x.l
    · have h₁ : (W.T x).l ∈ W.rough :=
        mem_filter.mpr ⟨(W.TAt ha).1,fun h => n ⟨⟨ha,he⟩,hu,h⟩⟩
      have h₂ : W.system.Patch (W.cross (W.T x)).l := by simpa [T] using he
      exact mem_union_right _ (mem_filter.mpr ⟨hx,mem_filter.mpr
        ⟨mem_fans.mpr ⟨h₁,(W.TAt ha).2⟩,h₂⟩⟩)
    exact mem_union_left _ (mem_fans.mpr ⟨mem_filter.mpr ⟨ha.1,he⟩,ha.2⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hb _))

lemma orientation {b : ℕ} (h : (fans P W.rough).card + W.boundary.card ≤ 2*b) :
    ∃ d, (W.stops d).card ≤ b := by
  have hs : (W.stops true).card + (W.stops false).card = W.breaks.card := by
    have h := card_filter_add_card_filter_not (s := W.breaks) (fun x => x.dir = true)
    simpa [stops] using h
  have := W.few_breaks
  by_cases he : (W.stops true).card ≤ b
  · exact ⟨true,he⟩
  exact ⟨false,by omega⟩

/-- A state at the start already covers the preceding crossing. -/
lemma before {F : CubicForm} (s : W.system.State F (W.system.next x))
    (h : W.usable (W.system.next x)) : ∀ p ∈ onLine P x.l, ZeroAt F p := by
  have ht := h.1.opp.edge
  change Rotation.Tri (P := P) (W.system.prev (W.system.next x)) at ht
  rw [Rotation.prev_next] at ht
  have h₁ := s.qp
  have h₂ := s.rp
  have h₃ := s.p
  rw [Rotation.prev_next] at h₁ h₂
  rw [Rotation.next_p] at h₃
  rw [(W.system.row ht.1 ht.2).2]
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact h₃
  · exact h₁
  exact h₂

def Provides (d : Bool) (T : Point → Finset CubicForm) : Prop :=
  ∀ x ∈ W.stops d, ∃ F ∈ T x.p, (∀ p ∈ onLine P x.l, ZeroAt F p) ∧
    (W.usable (W.system.next x) → W.system.State F (W.system.next x))

lemma provide (d : Bool) :
    ∃ T, W.Provides d T ∧ ∑ p ∈ P, (T p).card ≤ (W.stops d).card := by
  have hh : ∀ x ∈ W.stops d, ∃ F,
      (∀ p ∈ onLine P x.l, ZeroAt F p) ∧
      (W.usable (W.system.next x) → W.system.State F (W.system.next x)) := by
    intro x hx
    by_cases h : W.usable (W.system.next x)
    · obtain ⟨F,hF⟩ := Rotation.start W.system (W.system.next x)
      exact ⟨F,W.before hF h,fun _ => hF⟩
    obtain ⟨F,hF⟩ := zero_on_line (W.mem_stops.mp hx).1.1
    exact ⟨F,hF,fun e => (h e).elim⟩
  let G (x : Flag) : CubicForm :=
    if h : x ∈ W.stops d then (hh x h).choose else (Rotation.start W.system x).choose
  let T (p : Point) := ((W.stops d).filter fun x => x.p = p).image G
  refine ⟨T,?_,?_⟩
  · intro x hx
    have hm : G x ∈ T x.p := mem_image_of_mem G (mem_filter.mpr ⟨hx,rfl⟩)
    have hg : G x = (hh x hx).choose := dite_eq_left hx
    rw [hg] at hm
    exact ⟨_,hm,(hh x hx).choose_spec⟩
  have ha : Set.MapsTo Flag.p (W.stops d : Set Flag) P :=
    fun _ h => (mem_onLine.mp (W.mem_stops.mp h).1.2).1
  rw [card_eq_sum_card_fiberwise ha]
  exact sum_le_sum fun _ _ => card_image_le

def orderIndex (d : Bool) (x : Flag) :=
  ((spanned P).filter fun l => W.t d l < W.t d x.l).card

lemma prior {d : Bool} (h : W.usable x) (hx : x.dir = d) :
    W.orderIndex d (W.system.prev x) < W.orderIndex d x ∧ (W.system.prev x).dir = d := by
  have hn : (W.cross x.o).l ≠ x.o.l := h.1.opp.2.1.ne rfl h.1.1.o'
  have hd : x.o.dir = !d := by simp [Flag.o,hx]
  have he := (cross_step hn).lt
  rw [hd] at he
  simp only [t_not,neg_lt_neg_iff,Flag.ol] at he
  refine ⟨?_,by change (W.cross x.o).dir = d; rw [cross_dir hn,hd,Bool.not_not]⟩
  apply card_lt_card
  constructor
  · intro l hl
    obtain ⟨hl,lt⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨hl,lt.trans he⟩
  intro hs
  have hm : (W.system.prev x).l ∈ spanned P := (W.crossAt h.1.1.o').1
  exact (mem_filter.mp (hs (mem_filter.mpr ⟨hm,he⟩))).2.false

lemma traceRun {T : Point → Finset CubicForm} {d} (h : W.Provides d T)
    (x : Flag) (hs : W.usable x) (hd : x.dir = d) :
    ∃ F ∈ T x.p, W.system.State F x := by
  have he := W.prior hs hd
  let y := W.system.prev x
  have hy : Flag.At P y := W.crossAt hs.1.1.o'
  have h₁ : W.system.next y = x := W.system.next_prev _
  have h₂ : W.usable (W.system.next y) := h₁.symm ▸ hs
  by_cases hc : W.usable y
  · obtain ⟨F,hF,hf⟩ := traceRun h y hc he.2
    have ht := hf.advance hc.1 h₂.1 hc.2 h₂.2
    rw [h₁] at ht
    exact ⟨F,by simpa only [y,Rotation.prev_p] using hF,ht⟩
  obtain ⟨F,hF,_,hf⟩ := h y (W.mem_stops.mpr ⟨hy,hc,he.2⟩)
  exact ⟨F,by simpa only [y,Rotation.prev_p] using hF,by simpa [h₁] using hf h₂⟩
termination_by W.orderIndex d x
decreasing_by exact he.1

theorem cover_limit {k : ℕ} (hb : (fans P W.rough).card + W.boundary.card ≤
    2 * (k * P.card)) : CoverBudget P k := by
  obtain ⟨d,hd⟩ := W.orientation hb
  obtain ⟨T,hT,hc⟩ := W.provide d
  refine ⟨T,?_,hc.trans hd⟩
  intro p hp q hq ne
  let x := Flag.mk (joinPair (p,q)) p d
  have ha : Flag.At P x := ⟨join_mem hp hq ne,mem_onLine.mpr
    ⟨hp,left_mem_affineSpan_pair _ _ _⟩⟩
  by_cases hs : W.usable x
  · obtain ⟨F,hF,h⟩ := W.traceRun hT x hs rfl
    exact ⟨F,hF,h.covers hs.1⟩
  obtain ⟨F,hF,h,_⟩ := hT x (W.mem_stops.mpr ⟨ha,hs,rfl⟩)
  exact ⟨F,hF,h⟩

end Sweep

theorem Competitive.cover (h : Competitive P) (hn : 4 ≤ P.card) : CoverBudget P 50 := by
  obtain ⟨W⟩ := Sweep.exists_sweep P
  apply W.cover_limit
  have := h.rough_flags W hn
  have := W.boundary_limit h hn
  omega

end Orchard
