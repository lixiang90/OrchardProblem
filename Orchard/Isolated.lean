module

public import Orchard.LeanCover

/-! An isolated interruption has good patches on both sides. A non-triple
crossing can never cause such an interruption. The remaining interruptions
inject into two copies of the set of non-triangular finite corners. -/
@[expose] public section
noncomputable section
namespace Orchard.Sweep
open Finset
open scoped Classical

variable {P : Finset Point} (W : Sweep P) {x : Flag}

def isolated := W.breaks.filter fun x =>
  W.usable (W.system.prev x) ∧ W.usable (W.system.next x)

lemma same_germ {y : Flag} (hl : y.l = x.l) (hp : y.p = x.p) : y = x ∨ y = x.o := by
  rcases x with ⟨a,p,d⟩
  rcases y with ⟨b,q,f⟩
  simp only at hl hp
  subst b q
  cases f <;> cases d <;> simp [Flag.o]

lemma opposite_gap (hn : 4 ≤ P.card) (hx : Flag.At P x)
    (bad : ¬ W.system.Patch x.l) (u : W.system.Patch (W.cross x).l)
    (v : W.system.Patch (W.cross x.o).l) :
    W.rot x ∈ W.openCorners ∨ W.rot x.o ∈ W.openCorners := by
  have ht : x.l ∈ rich P 3 := by
    have hh : (W.cross (W.cross x)).l ∈ rich P 3 :=
      u.2 _ rfl (W.crossAt hx)
    simpa using hh
  have cyc := W.rot3 hx ht
  have cyc' := W.rot3 hx.o' ht
  rw [Flag.oo] at cyc'
  have go (y : Flag) (hy : Flag.At P y) (e : y.l = x.l) :
      y = x ∨ y = x.o ∨ y = W.rot x ∨ y = W.rot x.o ∨
        y = W.rot (W.rot x) ∨ y = W.rot (W.rot x.o) := by
    have hh := hy.2
    rw [e,(W.rotRow hx ht).2,mem_insert,mem_insert,mem_singleton] at hh
    have hr : W.rot x.o = (W.rot x).o := W.system.ro _
    have hr' : W.rot (W.rot x.o) = (W.rot (W.rot x)).o := by
      rw [hr]; exact W.system.ro _
    rw [hr',hr]
    rcases hh with h|h|h
    · exact (same_germ e h).imp_right Or.inl
    · exact .inr (.inr ((same_germ (x := W.rot x) e h).imp_right Or.inl))
    exact .inr (.inr (.inr (.inr (same_germ (x := W.rot (W.rot x)) e h))))
  have h₁ := W.left_patch hx u
  have h₂ := W.left_patch hx.o' v
  have h₃ := W.right_patch (W.rotAt (W.rotAt hx)) (by rw [T,cyc]; exact v)
  have h₄ := W.right_patch (W.rotAt (W.rotAt hx.o')) (by rw [T,cyc']; exact u)
  have irr : ¬ W.system.Regular x.l := by
    intro r
    apply bad
    refine ⟨r,?_⟩
    intro y e hy
    rcases go y hy e with rfl|rfl|rfl|rfl|rfl|rfl
    · exact u.1.1
    · exact v.1.1
    · exact h₁.2
    · exact h₂.2
    · exact h₃.2
    exact h₄.2
  obtain ⟨y,hy,e⟩ := W.finite_corner ht hn irr
  obtain ⟨hg,hi⟩ := mem_sdiff.mp (mem_sdiff.mp hy).1
  rcases go y (mem_germs.mp hg) e with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (hi h₁.1).elim
  · exact (hi h₂.1).elim
  · exact Or.inl hy
  · exact Or.inr hy
  · exact (hi h₃.1).elim
  exact (hi h₄.1).elim

lemma isolated_corner (hn : 4 ≤ P.card) (hx : x ∈ W.isolated) :
    W.rot x.o ∈ W.openCorners ∨ W.rot (W.system.above x) ∈ W.openCorners := by
  obtain ⟨hb,hp,hq⟩ := mem_filter.mp hx
  obtain ⟨hg,hnx⟩ := mem_filter.mp hb
  have ha := mem_germs.mp hg
  by_cases hc : W.system.Patch x.l
  · have hr : W.system.Ready x := ⟨ha,hc⟩
    have h₁ : W.system.next (W.system.above (W.system.prev x)) = W.system.above x := by
      have hh := hp.1.move_up (by rw [Rotation.next_prev]; exact hr)
      rwa [Rotation.next_prev] at hh
    have h₂ : W.system.prev (W.system.above x) = W.system.above (W.system.prev x) := by
      rw [← h₁,Rotation.prev_next]
    have u : W.system.Patch (W.system.next (W.system.above x)).l := by
      rw [hr.move_up hq.1]; exact hq.2.2
    have v : W.system.Patch (W.system.prev (W.system.above x)).l := by
      rw [h₂]; exact hp.2.2
    have h₃ := W.aboveAt ha
    right
    apply (W.opposite_gap hn h₃ (fun n => hnx ⟨hr,h₃,n⟩) u v).resolve_right
    intro hw
    have hh : W.rot (W.system.above x).o = W.cross (W.rot x) := by
      change W.system.R (W.system.above x).o = W.system.E (W.system.R x)
      rw [Rotation.ro,Rotation.above,hr.turn.edge.cycle,Flag.oo]
    have hy : W.system.Patch (W.cross (W.rot (W.system.above x).o)).l := by
      rw [hh,cross_cross]; exact hc
    exact (mem_sdiff.mp (mem_sdiff.mp hw).1).2
      (W.left_patch (W.rotAt h₃.o') hy).1
  left
  apply (W.opposite_gap hn ha hc hq.1.2 hp.1.2).resolve_left
  intro hw
  have hh := hp.1.up_eq
  rw [Rotation.next_prev] at hh
  have hy : W.system.Patch (W.T (W.rot x)).l := by
    change W.system.Patch (W.system.E (W.system.R (W.system.R x))).l
    rw [← hh,Rotation.rl]
    have hh' := hp.2.2
    rw [Rotation.above,Rotation.rl,Rotation.rl] at hh'
    exact hh'
  exact (mem_sdiff.mp (mem_sdiff.mp hw).1).2 (W.right_patch (W.rotAt ha) hy).1

lemma isolated_limit (hn : 4 ≤ P.card) :
    W.isolated.card ≤ 2 * W.openCorners.card := by
  let S := W.isolated.filter fun x => W.rot x.o ∈ W.openCorners
  have ha {x} (hx : x ∈ W.isolated) : Flag.At P x :=
    mem_germs.mp (mem_filter.mp (mem_filter.mp hx).1).1
  have hs : S.card ≤ W.openCorners.card := by
    refine card_le_card_of_injOn (fun x : Flag => W.rot x.o) (fun _ h => (mem_filter.mp h).2) ?_
    intro x hx y hy he
    have hh := rotInj (ha (mem_filter.mp hx).1).o' (ha (mem_filter.mp hy).1).o' he
    simpa using congrArg Flag.o hh
  have ht : (W.isolated \ S).card ≤ W.openCorners.card := by
    apply card_le_card_of_injOn (fun x => W.rot (W.system.above x))
    · intro x hx
      obtain ⟨hx,n⟩ := mem_sdiff.mp hx
      exact (W.isolated_corner hn hx).resolve_left fun e => n (mem_filter.mpr ⟨hx,e⟩)
    intro x hx y hy e
    have a := ha (mem_sdiff.mp hx).1
    have b := ha (mem_sdiff.mp hy).1
    have h := rotInj (W.aboveAt a) (W.aboveAt b) e
    exact Tinj a b (rotInj (W.TAt a) (W.TAt b)
      (rotInj (W.rotAt (W.TAt a)) (W.rotAt (W.TAt b)) h))
  have := card_le_card_sdiff_add_card (s := W.isolated) (t := S)
  omega

end Orchard.Sweep
