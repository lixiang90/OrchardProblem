module

public import Orchard.Hexagon

/-! A flag is a directed edge germ of the dual arrangement. The two operations
are rotation to the next germ, and crossing an edge to its opposite germ.
At an open end crossing acts as the identity. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical
structure Flag where
  l : Flat
  p : Point
  dir : Bool

namespace Flag
def o (x : Flag) : Flag := ⟨x.l,x.p,!x.dir⟩
@[simp] lemma ol (x : Flag) : x.o.l = x.l := rfl
@[simp] lemma op (x : Flag) : x.o.p = x.p := rfl
@[simp] lemma oo (x : Flag) : x.o.o = x := by cases x; simp [o]
def At (P : Finset Point) (x : Flag) : Prop := x.l ∈ spanned P ∧ x.p ∈ onLine P x.l
variable {x : Flag} {P : Finset Point}
lemma At.o' (h : At P x) : At P x.o := h
@[simp] lemma at_o : At P x.o ↔ At P x := Iff.rfl
end Flag

structure Rotation (P : Finset Point) where
  R : Flag → Flag
  E : Flag → Flag
  rl : ∀ x, (R x).l = x.l
  ro : ∀ x, R x.o = (R x).o
  ra : ∀ {x}, Flag.At P x → Flag.At P (R x)
  ep : ∀ x, (E x).p = x.p
  ea : ∀ {x}, Flag.At P x → Flag.At P (E x)
  ee : ∀ x, E (E x) = x
  r3 : ∀ {x}, Flag.At P x → x.l ∈ rich P 3 → R (R (R x)) = x.o
  row : ∀ {x}, Flag.At P x → x.l ∈ rich P 3 →
    Row P x.l x.p (R x).p (R (R x)).p
  sep : ∀ {x}, Flag.At P x → (E x).l ≠ x.l → (E x.o).l ≠ (E x).l

namespace Rotation
variable {P : Finset Point} (D : Rotation P) {x y : Flag}
attribute [simp] rl ro ep ee

def Closed (x : Flag) := D.R (D.E (D.R (D.E (D.R x)))) = D.E x

def Regular (l : Flat) : Prop := l ∈ rich P 3 ∧
  ∀ x : Flag, x.l = l → Flag.At P x → (D.E x).l ≠ x.l ∧ D.Closed x

def Patch (l : Flat) : Prop := D.Regular l ∧
  ∀ x : Flag, x.l = l → Flag.At P x → (D.E x).l ∈ rich P 3

def Clean (l : Flat) : Prop := D.Patch l ∧
  ∀ x : Flag, x.l = l → Flag.At P x → D.Patch (D.E x).l

def Tri (x : Flag) := Flag.At P x ∧ x.l ∈ rich P 3
def Ready (x : Flag) := Flag.At P x ∧ D.Patch x.l
def Safe (x : Flag) := Flag.At P x ∧ D.Clean x.l

variable {D}

lemma Regular.ne {l : Flat} (h : D.Regular l) (e : x.l = l) (hx : Flag.At P x) :
    (D.E x).l ≠ x.l := (h.2 _ e hx).1

lemma Regular.inj {l : Flat} (h : D.Regular l) (e : x.l = l) (e' : y.l = l)
    (hx : Flag.At P x) (hy : Flag.At P y) (hh : (D.E x).l = (D.E y).l) : x = y := by
  have hxy : x.p = y.p := by
    by_contra n
    have he₁ := (mem_onLine.mp (D.ea hx).2).2
    have he₂ := (mem_onLine.mp (D.ea hy).2).2
    rw [D.ep] at he₁ he₂
    rw [← hh] at he₂
    have he₃ := (mem_onLine.mp hy.2).2
    rw [e',← e] at he₃
    exact h.ne e hx ((join_eq (D.ea hx).1 he₁ he₂ n).symm.trans
      (join_eq hx.1 (mem_onLine.mp hx.2).2 he₃ n))
  have h' : y = x ∨ y = x.o := by
    rcases x with ⟨x,p,d⟩
    rcases y with ⟨y,q,b⟩
    simp only at e e' hxy
    subst x y q
    cases d <;> cases b <;> simp [Flag.o]
  rcases h' with rfl|rfl
  · rfl
  exact (D.sep hx (h.ne e hx) hh.symm).elim

variable (D)
def next (x : Flag) := (D.E x).o
def prev (x : Flag) := D.E x.o
def above (x : Flag) := D.R (D.R (D.E (D.R x)))
def below (x : Flag) := (D.R (D.E (D.R (D.R x)).o)).o
def q (x : Flag) := (D.R x).p
def r (x : Flag) := (D.R (D.R x)).p
@[simp] lemma prev_next (x : Flag) : D.prev (D.next x) = x := by simp [prev,next]
@[simp] lemma next_prev (x : Flag) : D.next (D.prev x) = x := by simp [prev,next]
@[simp] lemma next_p (x : Flag) : (D.next x).p = x.p := D.ep x
@[simp] lemma prev_p (x : Flag) : (D.prev x).p = x.p := D.ep x.o
variable {D}

lemma Ready.tri (h : D.Ready x) : Tri (P := P) x := ⟨h.1,h.2.1.1⟩
lemma Safe.ready (h : D.Safe x) : D.Ready x := ⟨h.1,h.2.1⟩
lemma Ready.turn (h : D.Ready x) : D.Ready (D.R x) := ⟨D.ra h.1,by rw [rl]; exact h.2⟩
lemma Ready.opp (h : D.Ready x) : D.Ready x.o := ⟨h.1,h.2⟩
lemma Ready.edge (h : D.Ready x) : Tri (P := P) (D.E x) := ⟨D.ea h.1,h.2.2 _ rfl h.1⟩
lemma Ready.face (h : D.Ready x) : D.Closed x := (h.2.1.2 x rfl h.1).2
lemma Safe.up (h : D.Safe x) : D.Ready (D.above x) :=
  ⟨D.ra (D.ra (D.ea (D.ra h.1))), by
    rw [above,D.rl,D.rl]
    exact h.2.2 _ (D.rl x) (D.ra h.1)⟩

lemma Tri.turn (h : Tri (P := P) x) (D : Rotation P) : Tri (P := P) (D.R x) :=
  ⟨D.ra h.1,by rw [rl]; exact h.2⟩
lemma Tri.opp (h : Tri (P := P) x) : Tri (P := P) x.o := ⟨h.1,h.2⟩
lemma Tri.cycle (h : Tri (P := P) x) (D : Rotation P) : D.R (D.R (D.R x)) = x.o :=
  D.r3 h.1 h.2

/-- The two descriptions of the upper vertex of a triangular face agree. -/
lemma Ready.up_eq (h : D.Ready x) : D.R (D.E (D.R x)) = D.E (D.R (D.R (D.next x))) := by
  have e := congrArg (fun z => D.R (D.R z)) h.face
  change D.R (D.R (D.R (D.E (D.R (D.E (D.R x)))))) = D.R (D.R (D.E x)) at e
  have t := h.face
  unfold Closed at t
  have hh : Tri (P := P) (D.E (D.R (D.E (D.R x)))) :=
    ⟨D.ea (D.ra h.turn.edge.1),by rw [← D.rl (D.E _),t]; exact h.edge.2⟩
  rw [hh.cycle] at e
  have e' := congrArg (fun z => D.E z.o) e
  simpa [next] using e'

lemma Ready.down_eq (h : D.Ready x) : D.R (D.E (D.R (D.next x)).o) = D.E (D.R (D.R x)).o := by
  have he := h.turn.turn.opp.up_eq
  have hl : D.R (D.R (D.R x)).o = x := by rw [ro,h.tri.cycle,Flag.oo]
  rw [hl] at he
  have t := h.turn.turn.opp.edge
  have hf := congrArg (fun z => D.R (D.E z)) he
  change D.R (D.E (D.R (D.E x))) =
    D.R (D.E (D.E (D.R (D.R (D.next (D.R (D.R x)).o))))) at hf
  rw [ee,next,ro,ro,ro,t.cycle,Flag.oo] at hf
  simpa [next] using hf

end Rotation
end Orchard
