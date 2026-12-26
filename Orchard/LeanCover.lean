module

public import Orchard.Boundary

/-! Propagate a cubic through each run and include the two adjacent crossings. -/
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

/-- The first hexagon completion also covers the crossing just after the run. -/
lemma after {F : CubicForm} (s : W.system.State F x) (h : W.usable x) :
    ∀ p ∈ onLine P (W.system.next x).l, ZeroAt F p := by
  have hr := (h.1.hex s.p s.q s.r s.qp s.rp s.u s.v).mp s.qn
  have ht : Rotation.Tri (P := P) (W.system.next x) := h.1.edge.opp
  rw [(W.system.row ht.1 ht.2).2]
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · rw [Rotation.next_p]
    exact s.p
  · exact s.qn
  exact hr

def starts (d : Bool) := (W.stops d).filter fun x => W.usable (W.system.next x)
def middle (d : Bool) := (W.stops d).filter fun x =>
  ¬ W.usable (W.system.next x) ∧ ¬ W.usable (W.system.prev x)

def Provides (d : Bool) (T : Point → Finset CubicForm) : Prop :=
  ∀ x ∈ W.starts d, ∃ F ∈ T x.p, W.system.State F (W.system.next x)

lemma provide (d : Bool) :
    ∃ T, W.Provides d T ∧ (∀ p, ∀ F ∈ T p, ZeroAt F p) ∧
      ∑ p ∈ P, (T p).card ≤ (W.starts d).card := by
  let G := fun x => (Rotation.start W.system (W.system.next x)).choose
  let T (p : Point) := ((W.starts d).filter fun x => x.p = p).image G
  refine ⟨T,?_,?_,?_⟩
  · intro x hx
    exact ⟨G x,mem_image_of_mem G (mem_filter.mpr ⟨hx,rfl⟩),
      (Rotation.start W.system (W.system.next x)).choose_spec⟩
  · intro p F hF
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hF
    have hh := (Rotation.start W.system (W.system.next x)).choose_spec.p
    rw [Rotation.next_p,(mem_filter.mp hx).2] at hh
    exact hh
  have ha : Set.MapsTo Flag.p (W.starts d : Set Flag) P :=
    fun _ h => (mem_onLine.mp (W.mem_stops.mp (mem_filter.mp h).1).1.2).1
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
  obtain ⟨F,hF,hf⟩ := h y (mem_filter.mpr ⟨W.mem_stops.mpr ⟨hy,hc,he.2⟩,h₂⟩)
  exact ⟨F,by simpa only [y,Rotation.prev_p] using hF,by simpa [h₁] using hf⟩
termination_by W.orderIndex d x
decreasing_by exact he.1

end Sweep
end Orchard
