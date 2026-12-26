module

public import Orchard.Rotation

/-! Propagation along a strip of triangular faces. -/
@[expose] public section
noncomputable section
namespace Orchard.Rotation
open Finset
open scoped Classical
variable {P : Finset Point} {D : Rotation P} {x : Flag} {F : CubicForm}

lemma Ready.corner (h : D.Ready x) : D.q (D.E (D.R x)) = D.r (D.E x) := by
  simpa [q,r,next] using congrArg Flag.p h.up_eq

lemma Ready.ne (h : D.Ready x) :
    (D.E x).l ≠ (D.E x.o).l ∧ (D.E x).l ≠ (D.E (D.R (D.R x)).o).l ∧
    (D.E x).l ≠ (D.E (D.R x)).l := by
  have hn : x ≠ x.o := by
    intro he
    have e := congrArg Flag.dir he
    simp [Flag.o] at e
  have ne : ∀ y : Flag, Flag.At P y → y.l = x.l → x ≠ y → (D.E x).l ≠ (D.E y).l :=
    fun _ hy he n hh => n (h.2.1.inj rfl he h.1 hy hh)
  refine ⟨ne _ h.opp.1 rfl hn,ne _ h.turn.turn.opp.1 (by simp) ?_,
    ne _ h.turn.1 (by simp) ?_⟩
  · intro e
    have hx := congrArg D.R e
    rw [ro,h.tri.cycle,Flag.oo] at hx
    rw [hx,hx] at e
    exact hn e
  intro e
  have hh := h.tri.cycle D
  rw [← e,← e,← e] at hh
  exact hn hh

lemma Ready.hex (h : D.Ready x) (hp : ZeroAt F x.p) (hq : ZeroAt F (D.q x))
    (hr : ZeroAt F (D.r x)) (hw : ZeroAt F (D.q (D.prev x)))
    (hz : ZeroAt F (D.r (D.prev x))) (hs : ZeroAt F (D.above x).p)
    (ht : ZeroAt F (D.below x).p) :
    ZeroAt F (D.q (D.next x)) ↔ ZeroAt F (D.r (D.next x)) := by
  have hh (y) (hy : D.Ready y) : Row P (D.E y).l y.p (D.q (D.E y)) (D.r (D.E y)) := by
    simpa [q,r] using D.row hy.edge.1 hy.edge.2
  have e₁ := h.corner
  have e₂ := h.turn.corner
  have e₃ := h.turn.turn.corner
  have e₄ := h.opp.corner
  have e₅ := h.opp.turn.corner
  have e₆ := h.turn.turn.opp.corner
  rw [h.tri.cycle] at e₃
  rw [ro] at e₄
  rw [ro,ro] at e₅
  rw [ro,h.tri.cycle,Flag.oo] at e₆
  have hn := h.turn.turn.ne
  have hn' := h.turn.opp.ne
  rw [h.tri.cycle,ro,Flag.oo] at hn
  simp only [ro,h.tri.cycle,Flag.oo] at hn'
  have H := @hexagon P F (D.E x).l (D.E (D.R x)).l (D.E (D.R (D.R x))).l
    (D.E x.o).l (D.E (D.R x).o).l (D.E (D.R (D.R x)).o).l
  simp only [q,r,next,prev,above,below,ro,Flag.op] at hp hq hr hw hz hs ht ⊢
  refine H ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp hq hr hw hz hs ht
  · exact hh _ h
  · have hc := hh _ h.turn.turn
    rw [e₂,← e₃] at hc
    refine ⟨hc.1,?_⟩
    rw [hc.2]
    ext
    simp [q,r,or_left_comm,or_comm]
  · have he := hh _ h.turn.opp
    rw [e₄,← e₅] at he
    refine ⟨he.1,?_⟩
    rw [he.2]
    ext
    simp [q,r,or_left_comm,or_comm]
  · exact hh _ h.opp
  · have hf := hh _ h.turn.turn.opp
    rw [← e₆] at hf
    refine ⟨hf.1,?_⟩
    rw [hf.2]
    ext
    simp [q,or_left_comm,or_comm]
  · have hb := hh _ h.turn
    rw [e₁] at hb
    refine ⟨hb.1,?_⟩
    rw [hb.2]
    ext
    simp [r,or_left_comm,or_comm]
  exact ⟨h.ne,⟨hn.2.2,hn.1,hn.2.1⟩,⟨hn'.2.1,hn'.2.2,hn'.1⟩⟩

lemma Ready.diag (h : D.Ready x) :
    D.next (D.R (D.E (D.R (D.R x)))) = D.above x := by
  have hh := h.turn.up_eq
  rw [next,ro,ro] at hh
  unfold next above
  rw [hh,ee,Flag.oo]

lemma Ready.move_up (h : D.Ready x) (h' : D.Ready (D.next x)) :
    D.next (D.above x) = D.above (D.next x) := by
  rw [← h'.diag,above,h.up_eq]

lemma Ready.move_down (h : D.Ready x) (h' : D.Ready (D.next x)) :
    D.next (D.below x) = D.below (D.next x) := by
  have hh := h'.opp.diag
  rw [ro,ro] at hh
  have he := congrArg D.prev hh
  rw [prev_next,above,ro] at he
  unfold below
  rw [he,prev,next,h.down_eq]

lemma Ready.above_data (h : D.Ready x) :
    D.q (D.above x) = D.q x ∧ D.r (D.above x) = D.r (D.next x) ∧
    D.q (D.prev (D.above x)) = D.q (D.prev x) ∧
    D.r (D.prev (D.above x)) = D.r x ∧ (D.below (D.above x)).p = x.p := by
  have e : D.prev (D.above x) = D.R (D.E (D.R (D.R x))) := by rw [← h.diag,prev_next]
  have he := h.turn.turn.corner
  rw [h.tri.cycle] at he
  have t := h.turn.edge.cycle D
  have ht := h.turn.turn.edge.cycle D
  rw [e]
  refine ⟨?_,?_,he.symm,?_,?_⟩
  · simp [above,q,t]
  · rw [above,r,t,ro,Flag.op,h.up_eq,ep]; rfl
  · simp [r,ht]
  · rw [above,below,t,ro,Flag.oo,h.up_eq,ee,next,h.edge.opp.cycle]; simp

end Orchard.Rotation
