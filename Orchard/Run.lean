module

public import Orchard.Strip

/-! A single cubic suffices for an arbitrarily long clean run.
The extra point on the second parallel row is transported by triangular faces. -/
@[expose] public section
noncomputable section
namespace Orchard.Rotation
open Finset
open scoped Classical
variable {P : Finset Point} (D : Rotation P) (F : CubicForm) (x : Flag)

structure State : Prop where
  p : ZeroAt F x.p
  q : ZeroAt F (D.q x)
  r : ZeroAt F (D.r x)
  qp : ZeroAt F (D.q (D.prev x))
  rp : ZeroAt F (D.r (D.prev x))
  u : ZeroAt F (D.above x).p
  v : ZeroAt F (D.below x).p
  d : ZeroAt F (D.above (D.above x)).p
  qn : ZeroAt F (D.q (D.next x))

variable {D F x}

lemma start (D : Rotation P) (x : Flag) : ∃ F, D.State F x := by
  let L := [x.p,D.q x,D.r x,D.q (D.prev x),D.r (D.prev x),(D.above x).p,
    (D.below x).p,(D.above (D.above x)).p,D.q (D.next x)]
  obtain ⟨F,hF⟩ := Interp.nine (S := L.toFinset)
    ((List.toFinset_card_le L).trans (by simp [L]))
  exact ⟨F,by constructor <;> apply hF <;> simp [L]⟩

lemma State.covers (s : D.State F x) (h : D.Ready x) : ∀ p ∈ onLine P x.l, ZeroAt F p := by
  rw [(D.row h.1 h.tri.2).2]
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact s.p
  · exact s.q
  exact s.r

lemma State.step (s : D.State F x) (h : D.Safe x) (h' : D.Safe (D.next x)) :
    D.State F (D.next x) := by
  have ht := h.ready
  have hu := ht.move_up h'.ready
  have hv := ht.move_down h'.ready
  have hd := h.up.move_up (by rw [hu]; exact h'.up)
  have hr := (ht.hex s.p s.q s.r s.qp s.rp s.u s.v).mp s.qn
  have hu' : ZeroAt F (D.above (D.next x)).p := by rw [← hu,next_p]; exact s.u
  have hv' : ZeroAt F (D.below (D.next x)).p := by rw [← hv,next_p]; exact s.v
  have hd' : ZeroAt F (D.above (D.above (D.next x))).p := by
    rw [← hu,← hd,next_p]; exact s.d
  have hp' : ZeroAt F (D.next x).p := by rw [next_p]; exact s.p
  have hw : ZeroAt F (D.q (D.prev (D.next x))) := by rw [prev_next]; exact s.q
  have hz : ZeroAt F (D.r (D.prev (D.next x))) := by rw [prev_next]; exact s.r
  refine ⟨hp',s.qn,hr,hw,hz,hu',hv',hd',?_⟩
  apply (h'.ready.hex hp' s.qn hr hw hz hu' hv').mpr
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ht.above_data
  have he := h.up.hex (F := F) s.u (by rw [h₁]; exact s.q) (by rw [h₂]; exact hr)
    (by rw [h₃]; exact s.qp) (by rw [h₄]; exact s.r) s.d (by rw [h₅]; exact s.p)
  rw [hu,h'.ready.above_data.1,h'.ready.above_data.2.1] at he
  exact he.mp s.qn

end Orchard.Rotation
