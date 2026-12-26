module

public import Orchard.Chasles

/-! Incidence version of hexagon completion, with exact three-point lines. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset Interp
open scoped Classical
variable {P : Finset Point}

def Row (P : Finset Point) (l : Flat) (a b c : Point) : Prop :=
  l ∈ rich P 3 ∧ onLine P l = {a,b,c}

def Grid (P : Finset Point) (X : IX → Point) (R : I → Flat) :=
  ∀ i, Row P (R i) (X (i,0)) (X (i,1)) (X (i,2))

lemma Grid.props {X : IX → Point} {R : I → Flat} (h : Grid P X R) (i : I) :
    (∀ j, X (i,j) ∈ onLine P (R i)) ∧ Function.Injective (fun j => X (i,j)) := by
  let f : I → Point := fun j => X (i,j)
  have he : onLine P (R i) = univ.image f := by
    rw [(h i).2,show (univ : Finset I) = {0,1,2} from by decide]
    simp [f]
  rw [he]
  have hh := (mem_rich.mp (h i).1).2
  rw [he] at hh
  refine ⟨fun j => mem_image_of_mem f (mem_univ j),?_⟩
  intro j k hj
  exact card_image_iff.mp (show (univ.image f).card = univ.card from
      hh.trans (by simp [I])) (mem_univ j) (mem_univ k) hj

lemma grid_forms {X : IX → Point} {R C : I → Flat}
    (h : Grid P X R) (h' : Grid P (fun t => X t.swap) C) (hd : ∀ i j, R i ≠ C j) :
    ∃ L, rowSpec (liftPt ∘ X) L := by
  have he (i) : ∃ L : Lin, ∀ p, L (liftPt p) = 0 ↔ p ∈ R i := by
    obtain ⟨⟨a,b⟩,hab,e⟩ := mem_image.mp (mem_rich.mp (h i).1).1
    exact ⟨line a b,fun p => e ▸ line_zero (mem_offDiag.mp hab).2.2⟩
  choose L hl using he
  refine ⟨L,?_⟩
  intro i j k
  rw [Function.comp_apply,hl]
  have hp := mem_onLine.mp ((h'.props k).1 j)
  constructor
  · intro hi
    by_cases he : X (j,k) = X (i,k)
    · exact ((h'.props k).2 he).symm
    exact (hd i k ((join_eq (mem_rich.mp (h i).1).1 hi
      (mem_onLine.mp ((h.props i).1 k)).2 he).symm.trans (join_eq
      (mem_rich.mp (h' k).1).1 hp.2 (mem_onLine.mp ((h'.props k).1 i)).2 he))).elim
  rintro rfl
  exact (mem_onLine.mp ((h.props i).1 k)).2

def ZeroAt (F : CubicForm) (x : Point) := F.eval (liftPt x) = 0

theorem hexagon {F : CubicForm} {a b c d e f : Flat} {p q r u v w z s t : Point}
    (ha : Row P a p u v) (hc : Row P c w r s) (he : Row P e z t q)
    (hd : Row P d p w z) (hf : Row P f u r t) (hb : Row P b v s q)
    (hne : (a ≠ d ∧ a ≠ f ∧ a ≠ b) ∧ (c ≠ d ∧ c ≠ f ∧ c ≠ b) ∧
      (e ≠ d ∧ e ≠ f ∧ e ≠ b))
    (hp : ZeroAt F p) (hq : ZeroAt F q) (hr : ZeroAt F r)
    (hw : ZeroAt F w) (hz : ZeroAt F z) (hs : ZeroAt F s) (ht : ZeroAt F t) :
    ZeroAt F u ↔ ZeroAt F v := by
  let X : IX → Point := fun i => ![![p,u,v],![w,r,s],![z,t,q]] i.1 i.2
  let R : I → Flat := ![a,c,e]
  let C : I → Flat := ![d,f,b]
  have hR : Grid P X R := by
    intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 from (by decide : ∀ j : I, j = 0 ∨ j = 1 ∨ j = 2) i)
      with rfl|rfl|rfl
    · exact ha
    · exact hc
    · exact he
  have hC : Grid P (fun i => X i.swap) C := by
    intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 from (by decide : ∀ j : I, j = 0 ∨ j = 1 ∨ j = 2) i)
      with rfl|rfl|rfl
    · exact hd
    · exact hf
    · exact hb
  have hn : ∀ i j, R i ≠ C j := by
    simpa [R,C,I,Fin.forall_fin_succ] using hne
  obtain ⟨L,hL⟩ := grid_forms hR hC hn
  obtain ⟨M,hM⟩ := grid_forms hC hR (fun i j => (hn j i).symm)
  have fill (i : I) (h : ∀ j : IX, j ≠ (0,i) → ZeroAt F (X j)) : ZeroAt F (X (0,i)) := by
    by_contra n
    apply chasles hL (M := M) hM 0 i
    refine ⟨code F.tri,?_,?_⟩
    · rw [Function.comp_apply,V_code]
      exact n
    intro j hj
    rw [Function.comp_apply,V_code]
    exact h j hj
  constructor
  · intro hu
    exact fill 2 (by simp [IX,I,Prod.forall,Fin.forall_fin_succ,X,hp,hq,hr,hu,hw,hz,hs,ht])
  intro hv
  exact fill 1 (by simp [IX,I,Prod.forall,Fin.forall_fin_succ,X,hp,hq,hr,hv,hw,hz,hs,ht])

end Orchard
