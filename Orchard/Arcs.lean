module

public import Orchard.Axes

/-! Three cuts of the real projective pencil. The three open arcs are
disjoint by a determinant identity. In a chart cut at one of the three
directions, the corresponding arc is an ordinary bounded interval. -/
@[expose] public section
noncomputable section
namespace Orchard.Gaps
open Finset
open scoped Classical
variable {P : Finset Point} {a b c q x : Point}

def bracket (q a b c x : Point) := area q a x * area q b c

def arc (P : Finset Point) (q a b c : Point) :=
  P.filter fun x => 0 < bracket q b c a x * bracket q c a b x

lemma arc_disjoint : Disjoint (arc P q a b c) (arc P q b c a) := by
  apply disjoint_left.mpr
  intro x hx hx'
  have e : bracket q a b c x + bracket q b c a x + bracket q c a b x = 0 := by
    unfold bracket area
    ring
  have := (mem_filter.mp hx).2
  have := (mem_filter.mp hx').2
  nlinarith [congrArg (· * bracket q c a b x) e,sq_nonneg (bracket q c a b x)]

lemma short_arc (hn : P.card = 20) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) (q : Point) :
    (arc P q a b c).card ≤ 5 ∨ (arc P q b c a).card ≤ 5 ∨ (arc P q c a b).card ≤ 5 := by
  have sub : arc P q a b c ∪ arc P q b c a ∪ arc P q c a b ⊆ P \ {a,b,c} := by
    intro x hx
    refine mem_sdiff.mpr ⟨?_,?_⟩
    · simp only [mem_union,arc,mem_filter] at hx
      tauto
    simp only [mem_insert,mem_singleton]
    have none (a b c : Point) : a ∉ arc P q a b c ∧ b ∉ arc P q a b c ∧ c ∉ arc P q a b c := by
      have zero (x : Point) : area q x x = 0 := by unfold area; ring
      refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
      · have hh := (mem_filter.mp h).2
        unfold bracket at hh
        rw [show area q b a = -area q a b by unfold area; ring] at hh
        exact hh.not_ge (by nlinarith [sq_nonneg (area q a b * area q c a)])
      · simpa [bracket,zero] using (mem_filter.mp h).2
      · simpa [bracket,zero] using (mem_filter.mp h).2
    have h₁ := none a b c
    have h₂ := none b c a
    have h₃ := none c a b
    simp only [mem_union] at hx
    rintro (rfl|rfl|rfl) <;> tauto
  have hh := card_le_card sub
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨arc_disjoint.symm,arc_disjoint⟩),
    card_union_of_disjoint arc_disjoint,
    card_sdiff_of_subset (show ({a,b,c} : Finset Point) ⊆ P from
      insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))),
    card_insert_of_notMem (by simp [nab,nac]),card_pair nbc] at hh
  omega

lemma chart_arc {Y : Point → ℝ} {k : ℝ} (_hk : k ≠ 0)
    (hx : area a q x ≠ 0) (hb : area a q b ≠ 0) (hc : area a q c ≠ 0)
    (yb : Y x-Y b = k*area q x b/(area a q x * area a q b))
    (yc : Y x-Y c = k*area q x c/(area a q x * area a q c))
    (h : (Y x-Y b)*(Y x-Y c) < 0) :
    0 < bracket q b c a x * bracket q c a b x := by
  have e : -((Y x-Y b)*(Y x-Y c)) * (area a q x * area a q b * area a q c)^2 =
      k^2 * (bracket q b c a x * bracket q c a b x) := by
    rw [yb,yc]
    field_simp
    unfold bracket
    rw [show area q b x = -area q x b by unfold area; ring,
        show area q c x = -area q x c by unfold area; ring,
        show area q a b = -area a q b by unfold area; ring,
        show area q c a = area a q c by unfold area; ring]
    ring
  have hh := mul_pos (neg_pos.mpr h) (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hx hb) hc))
  rw [e] at hh
  exact pos_of_mul_pos_right hh (sq_nonneg k)

end Orchard.Gaps
