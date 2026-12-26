module

public import Orchard.Rim

/-! Charge a start caused by the upper row only when three consecutive
edges of the upper crossing all lead to good patches. -/
@[expose] public section
noncomputable section
namespace Orchard.Sweep
open Finset
open scoped Classical
variable {P : Finset Point} (W : Sweep P) {x : Flag} {l : Flat}

def gates := W.boundary.filter fun y => W.rot y ∈ W.boundary ∧ W.rot (W.rot y) ∈ W.boundary

lemma upper_gate (h : W.system.Ready x) (hn : ¬W.usable x)
    (hu : W.usable (W.system.next x)) : W.T x ∈ W.gates := by
  have ha := W.TAt h.1
  have hr : (W.T x).l ∈ W.rough :=
    mem_filter.mpr ⟨ha.1,fun e => hn ⟨h,W.aboveAt h.1,e⟩⟩
  have H (y : Flag) (hy : Flag.At P y) (e : y.l = (W.T x).l)
      (hp : W.system.Patch (W.cross y).l) : y ∈ W.boundary :=
    mem_filter.mpr ⟨mem_fans.mpr ⟨e.symm ▸ hr,hy.2⟩,hp⟩
  refine mem_filter.mpr ⟨H _ ha rfl (by simpa only [T,cross_cross,rot_l] using h.2),
    H _ (W.rotAt ha) rfl ?_,H _ (W.rotAt (W.rotAt ha)) rfl ?_⟩
  · have he : W.rot (W.T (W.T x)) = W.cross x := h.face
    change W.system.Patch (W.T (W.T x)).l
    rw [← W.rot_l (W.T (W.T x)),he]
    exact hu.1.2
  change W.system.Patch (W.system.next (W.system.above x)).l
  rw [h.move_up hu.1]
  exact hu.2.2

lemma count_starts :
    (W.starts true).card + (W.starts false).card ≤ W.boundary.card + W.gates.card := by
  let S := W.breaks.filter fun y => W.usable (W.system.next y)
  let A := S.filter fun y => W.system.Patch y.l
  have hc : (W.starts true).card + (W.starts false).card = S.card := by
    simpa only [starts,stops,S,filter_filter,and_comm,Bool.not_eq_true] using
      (card_filter_add_card_filter_not (s := S) (fun y => y.dir = true))
  have ha : A.card ≤ W.gates.card := by
    apply card_le_card_of_injOn W.T
    · intro y hy
      obtain ⟨hs,hp⟩ := mem_filter.mp hy
      obtain ⟨hb,hu⟩ := mem_filter.mp hs
      obtain ⟨hg,hn⟩ := mem_filter.mp hb
      exact W.upper_gate ⟨mem_germs.mp hg,hp⟩ hn hu
    intro y hy z hz e
    exact Tinj (mem_germs.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hy).1).1).1)
      (mem_germs.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).1) e
  have hb : S \ A ⊆ W.boundary := by
    intro y hy
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hy
    obtain ⟨hb,hu⟩ := mem_filter.mp hs
    have hy := mem_germs.mp (mem_filter.mp hb).1
    exact mem_filter.mpr ⟨mem_fans.mpr ⟨mem_filter.mpr ⟨hy.1,fun hp =>
      hn (mem_filter.mpr ⟨hs,hp⟩)⟩,hy.2⟩,hu.1.2⟩
  have := card_le_card hb
  have := card_le_card_sdiff_add_card (s := S) (t := A)
  omega

lemma rotate_fan (h : l ∈ rich P 3) {S : Finset Flag} (hs : S ⊆ fanAt P l) :
    S.image W.rot ⊆ fanAt P l := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨e,hp⟩ := mem_fanAt.mp (hs hx)
  subst l
  exact mem_fanAt.mpr ⟨rfl,(W.rotAt (x := x) ⟨(mem_rich.mp h).1,hp⟩).2⟩

lemma full_orbit (h : l ∈ rich P 3) {S : Finset Flag} (hs : S ⊆ fanAt P l)
    (hne : S.Nonempty) (hr : ∀ y ∈ S, W.rot y ∈ S) : 6 ≤ S.card := by
  have ha (y : Flag) (hy : y ∈ S) : Flag.At P y ∧ y.l ∈ rich P 3 := by
    obtain ⟨e,hp⟩ := mem_fanAt.mp (hs hy)
    subst l
    exact ⟨⟨(mem_rich.mp h).1,hp⟩,h⟩
  have ho (y : Flag) (hy : y ∈ S) : y.o ∈ S := by
    rw [← W.rot3 (ha y hy).1 (ha y hy).2]
    exact hr _ (hr _ (hr _ hy))
  obtain ⟨y,hy⟩ := hne
  obtain ⟨ey,_⟩ := mem_fanAt.mp (hs hy)
  subst l
  have incl : fanAt P y.l ⊆ S := by
    intro z hz
    obtain ⟨ez,hz⟩ := mem_fanAt.mp hz
    rw [(W.rotRow (ha y hy).1 h).2,mem_insert,mem_insert,mem_singleton] at hz
    have aux (w : Flag) (hw : w ∈ S) (e : z.p = w.p) : z ∈ S := by
      rcases same_germ (ez.trans (mem_fanAt.mp (hs hw)).1.symm) e with rfl|rfl
      · exact hw
      exact ho _ hw
    rcases hz with e|e|e
    · exact aux _ hy e
    · exact aux _ (hr _ hy) e
    exact aux _ (hr _ (hr _ hy)) e
  have := card_le_card incl
  rwa [card_fanAt,(mem_rich.mp h).2] at this

def stepSet (S : Finset Flag) := S.filter fun y => W.rot y ∈ S

lemma shrink (h : l ∈ rich P 3) {S : Finset Flag} (hs : S ⊆ fanAt P l)
    (hne : S.Nonempty) (hl : S.card < 6) : (W.stepSet S).card < S.card := by
  apply card_lt_card
  refine ⟨filter_subset _ _,fun H => hl.not_ge (W.full_orbit h hs hne ?_)⟩
  exact fun y hy => (mem_filter.mp (H hy)).2

lemma grow (h : l ∈ rich P 3) {S : Finset Flag} (hs : S ⊆ fanAt P l)
    (hne : S.Nonempty) (hl : S.card < 6) : S.card < (S ∪ S.image W.rot).card := by
  apply card_lt_card
  refine ⟨subset_union_left,fun H => hl.not_ge (W.full_orbit h hs hne ?_)⟩
  exact fun y hy => H (mem_union_right _ (mem_image_of_mem W.rot hy))

def atLine (S : Finset Flag) (l : Flat) := S.filter fun x => x.l = l

lemma gate_cap (ht : l ∈ rich P 3) (hb : (atLine W.boundary l).card ≤ 4) :
    (atLine W.gates l).card ≤ (atLine W.boundary l).card - 2 := by
  let S := atLine W.boundary l
  have hs : S ⊆ fanAt P l := by
    intro y hy
    obtain ⟨hy',e⟩ := mem_filter.mp hy
    rw [← e]
    exact (mem_filter.mp (W.boundary_ports hy').2).1
  have hi : atLine W.gates l ⊆ W.stepSet (W.stepSet S) := by
    intro y hy
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    obtain ⟨hy,h₁,h₂⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hy,e⟩,mem_filter.mpr ⟨h₁,e⟩⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨h₁,e⟩,mem_filter.mpr ⟨h₂,e⟩⟩⟩
  rcases (W.stepSet S).eq_empty_or_nonempty with he|he
  · apply (card_le_card hi).trans
    rw [he]
    simp [stepSet]
  change S.card ≤ 4 at hb
  have h₁ := W.shrink ht hs (he.mono (filter_subset _ _)) (by omega)
  have h₂ := W.shrink ht (S := W.stepSet S) ((filter_subset _ _).trans hs) he (by omega)
  exact (card_le_card hi).trans (by change _ ≤ S.card-2; omega)

end Orchard.Sweep
