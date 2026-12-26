module

public import Orchard.Run
public import Orchard.Defects
public import Orchard.Intermediate

/-! The two directions at a defective crossing pay respectively for that
crossing and for a cubic through the following clean run. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset Interp
open scoped Classical

lemma form_on_line {P : Finset Point} {l : Flat} (hl : l ∈ spanned P) :
    ∃ L : Lin, (∃ v, L v ≠ 0) ∧ ∀ p ∈ onLine P l, L (liftPt p) = 0 := by
  obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hl
  have ne : a ≠ b := (mem_offDiag.mp h).2.2
  let L := line a b
  have hn : ∃ v, L v ≠ 0 := by
    by_contra! hn
    apply ne
    have hx := hn e₁
    have hy := hn e₂
    simp [e₁,e₂,L,line,x,y,z] at hx hy
    exact Prod.ext (by linarith) (by linarith)
  exact ⟨L,hn,fun _ hp => (line_zero ne).mpr (mem_onLine.mp hp).2⟩

lemma zero_on_line {P : Finset Point} {l : Flat} (hl : l ∈ spanned P) :
    ∃ F : CubicForm, ∀ p ∈ onLine P l, ZeroAt F p := by
  obtain ⟨L,⟨v,hv⟩,h⟩ := form_on_line hl
  refine ⟨⟨product L L L,v,by simp [hv]⟩,?_⟩
  intro p hp
  have he := h p hp
  change product L L L _ _ _ = 0
  simp [he]

namespace Sweep
variable {P : Finset Point} (W : Sweep P)
def bill := fans P W.unsafeLines

lemma mem_bill {x : Flag} : x ∈ W.bill ↔ Flag.At P x ∧ ¬ W.system.Clean x.l := by
  simp only [bill,mem_fans,unsafeLines,mem_filter,Flag.At]
  tauto

def rank (x : Flag) := ((spanned P).filter fun l => W.time l < W.time x.l).card

lemma earlier {x : Flag} (h : W.system.Safe x) (hx : x.dir = true) :
    W.rank (W.system.prev x) < W.rank x ∧ (W.system.prev x).dir = true := by
  have hn : (W.cross x.o).l ≠ x.o.l := h.ready.opp.2.1.ne rfl h.1.o'
  have hd : x.o.dir = false := by simp [Flag.o,hx]
  have he := (cross_step hn).lt
  rw [hd] at he
  simp only [t,sign,Bool.false_eq_true,↓reduceIte,neg_lt_neg_iff,Flag.ol] at he
  refine ⟨?_,by change (W.cross x.o).dir = true; rw [cross_dir hn,hd]; rfl⟩
  unfold rank
  apply card_lt_card
  constructor
  · intro l hl
    obtain ⟨hl,lt⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨hl,lt.trans he⟩
  intro hs
  have hm : (W.system.prev x).l ∈ spanned P := (W.crossAt h.1.o').1
  have ht := (mem_filter.mp (hs (mem_filter.mpr ⟨hm,he⟩))).2
  exact ht.false

def Offers (T : Point → Finset CubicForm) : Prop :=
  ∀ x ∈ W.bill,
    (x.dir = true → ∃ F ∈ T x.p, ∀ p ∈ onLine P x.l, ZeroAt F p) ∧
    (x.dir = false → ∃ F ∈ T x.p, W.system.State F (W.system.next x.o))

lemma follow {T : Point → Finset CubicForm} (h : W.Offers T)
    (x : Flag) (hs : W.system.Safe x) (hd : x.dir = true) :
    ∃ F ∈ T x.p, W.system.State F x := by
  have he := W.earlier hs hd
  let y := W.system.prev x
  have hy : Flag.At P y := W.crossAt hs.1.o'
  by_cases hc : W.system.Clean y.l
  · obtain ⟨F,hF,hf⟩ := follow h y ⟨hy,hc⟩ he.2
    have h₁ : W.system.next y = x := W.system.next_prev _
    have ht := hf.step ⟨hy,hc⟩ (by rw [h₁]; exact hs)
    rw [h₁] at ht
    exact ⟨F,by simpa only [y,Rotation.prev_p] using hF,ht⟩
  have hh : y.o ∈ W.bill := W.mem_bill.mpr ⟨hy.o',hc⟩
  have hd' : y.o.dir = false := by simp [Flag.o,y,he.2]
  obtain ⟨F,hF,hf⟩ := (h y.o hh).2 hd'
  exact ⟨F,by simpa only [Flag.op,y,Rotation.prev_p] using hF,by simpa [y] using hf⟩
termination_by W.rank x
decreasing_by exact he.1

lemma offers : ∃ T, W.Offers T ∧ ∑ p ∈ P, (T p).card ≤ W.bill.card := by
  have hh : ∀ x ∈ W.bill, ∃ F : CubicForm,
      (x.dir = true → ∀ p ∈ onLine P x.l, ZeroAt F p) ∧
      (x.dir = false → W.system.State F (W.system.next x.o)) := by
    intro x hx
    cases e : x.dir
    · obtain ⟨F,hF⟩ := Rotation.start W.system (W.system.next x.o)
      exact ⟨F,by simp,fun _ => hF⟩
    obtain ⟨F,hF⟩ := zero_on_line (W.mem_bill.mp hx).1.1
    exact ⟨F,fun _ => hF,by simp⟩
  let G (x : Flag) : CubicForm :=
    if h : x ∈ W.bill then (hh x h).choose else (Rotation.start W.system x).choose
  let T (p : Point) := (W.bill.filter fun x => x.p = p).image G
  refine ⟨T,?_,?_⟩
  · intro x hx
    have hm : G x ∈ T x.p := mem_image_of_mem G (mem_filter.mpr ⟨hx,rfl⟩)
    have hg : G x = (hh x hx).choose := dite_eq_left hx
    rw [hg] at hm
    exact ⟨fun e => ⟨_,hm,(hh x hx).choose_spec.1 e⟩,
      fun e => ⟨_,hm,(hh x hx).choose_spec.2 e⟩⟩
  have ha : Set.MapsTo Flag.p (W.bill : Set Flag) P :=
    fun _ h => (mem_onLine.mp (W.mem_bill.mp h).1.2).1
  rw [card_eq_sum_card_fiberwise ha]
  exact sum_le_sum (fun p _ => card_image_le)

include W in
theorem star (ho : N P 2 ≤ P.card) : StarCover P := by
  obtain ⟨T,hT,hc⟩ := W.offers
  refine ⟨T,?_,?_⟩
  · intro p hp q hq ne
    let x := Flag.mk (joinPair (p,q)) p true
    have ha : Flag.At P x := ⟨join_mem hp hq ne,mem_onLine.mpr
      ⟨hp,left_mem_affineSpan_pair _ _ _⟩⟩
    by_cases hs : W.system.Clean x.l
    · obtain ⟨F,hF,h⟩ := W.follow hT x ⟨ha,hs⟩ rfl
      exact ⟨F,hF,h.covers ⟨ha,hs.1⟩⟩
    exact (hT x (W.mem_bill.mpr ⟨ha,hs⟩)).1 rfl
  rcases P.eq_empty_or_nonempty with he|he
  · simp [he]
  have := card_pos.mpr he
  have hh : W.bill.card ≤ 15484*P.card + 147 := W.unsafe_count ho
  norm_num
  omega

end Sweep

theorem star_cover (P : Finset Point) (ho : N P 2 ≤ P.card) : StarCover P := by
  obtain ⟨W⟩ := Sweep.exists_sweep P
  exact W.star ho

theorem intermediate : IntermediateStructure := intermediate_of_stars star_cover

end Orchard
