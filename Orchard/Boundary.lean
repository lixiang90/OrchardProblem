module

public import Orchard.Budget

/-! Only boundaries between good and bad patches cost extra. At a triple
with an unclosed sector two of the six edges cannot lead to good patches.
An adjacent non-triple crossing rules out three consecutive edges. -/
@[expose] public section
noncomputable section
namespace Orchard.Sweep
open Finset
open scoped Classical
variable {P : Finset Point} (W : Sweep P) {x : Flag}

lemma rot_ne (h : Flag.At P x) : x ≠ W.rot x :=
  fun e => (W.spec h.1 h.2).ne h.1 (congrArg Flag.p e)

lemma rot_skip (h : Flag.At P x) (ht : x.l ∈ rich P 3) : x ≠ W.rot (W.rot x) :=
  fun e => (W.spec h.1 h.2).skip (W.spec h.1 (W.spec h.1 h.2).1) ht (congrArg Flag.p e)

lemma unturn (h : Flag.At P x) (ht : x.l ∈ rich P 3) :
    ∃ y, Flag.At P y ∧ W.rot y = x :=
  ⟨_,W.rotAt (W.rotAt h.o'),by rw [W.rot3 h.o' ht,Flag.oo]⟩

lemma ready_corner (h : W.system.Ready x) : x ∈ W.interior := by
  have he : W.rot (W.T (W.T x)) = W.cross x := h.face
  have hl : (W.T (W.T x)).l = (W.cross x).l := by
    rw [← W.rot_l (W.T (W.T x)),he]
  have ha := h.1
  have hr := h.2.1
  refine mem_filter.mpr ⟨mem_germs.mpr ha,closed_iff.mp h.face,
    (hr.ne (x := W.rot x) rfl (W.rotAt ha)).symm,?_,?_⟩
  · rw [hl]
    exact fun e => W.rot_ne ha (hr.inj (y := W.rot x) rfl rfl ha (W.rotAt ha) e.symm)
  · rw [hl]
    exact hr.ne rfl ha

lemma left_patch (ha : Flag.At P x) (h : W.system.Patch (W.cross x).l) :
    x ∈ W.interior ∧ (W.T x).l ∈ rich P 3 := by
  obtain ⟨y,hy,e⟩ := W.unturn (W.crossAt ha) h.1.1
  have ht : W.T y = x := by rw [T,e,cross_cross]
  have hr : W.system.Ready y := ⟨hy,by rw [← e] at h; exact h⟩
  have hi := W.ready_corner hr
  have hl : (W.T (W.T y)).l = (W.cross y).l :=
    by rw [← W.rot_l (W.T (W.T y)),show W.rot (W.T (W.T y)) = W.cross y from hr.face]
  rw [← ht]
  exact ⟨W.interior_next (Subset.refl _) (mem_image_of_mem _ hi),hl.symm ▸ hr.edge.2⟩

lemma right_patch (ha : Flag.At P x) (h : W.system.Patch (W.T x).l) :
    x ∈ W.interior ∧ (W.cross x).l ∈ rich P 3 := by
  have hr : W.system.Ready (W.T x) := ⟨W.TAt ha,h⟩
  have he : W.T (W.T (W.T x)) = x :=
    Tinj (W.TAt (W.TAt (W.TAt ha))) ha (closed_iff.mp hr.face)
  have hi := W.ready_corner hr
  have h₁ := W.interior_next (Subset.refl _) (mem_image_of_mem _ hi)
  have h₂ := W.interior_next (Subset.refl _) (mem_image_of_mem _ h₁)
  rw [he] at h₂
  have hl : (W.T (W.T x)).l = (W.cross x).l :=
    by rw [← W.rot_l (W.T (W.T x)),show W.rot (W.T (W.T x)) = W.cross x from closed_iff.mpr he]
  exact ⟨h₂,hl ▸ hr.turn.edge.2⟩

def ports (l : Flat) := (fanAt P l).filter fun y =>
  l ∈ rich P 3 ∧ W.system.Patch (W.cross y).l

lemma ports_limit {S : Finset Flag} (_ha : Flag.At P x)
    (hs : S ⊆ fanAt P x.l) (h : ∀ y ∈ S, ¬ W.system.Patch (W.cross y).l)
    (hc : S.card ≤ 6) : (W.ports x.l).card + S.card ≤ 6 := by
  by_cases ht : x.l ∈ rich P 3
  · have hd : Disjoint (W.ports x.l) S := disjoint_left.mpr fun y hy hz =>
      h _ hz (mem_filter.mp hy).2.2
    rw [← card_union_of_disjoint hd]
    apply (card_le_card (union_subset (filter_subset _ _) hs)).trans
    rw [card_fanAt,(mem_rich.mp ht).2]
  simp [ports,ht,hc]

lemma open_ports (hx : x ∈ W.openCorners) : (W.ports x.l).card ≤ 4 := by
  obtain ⟨hg,hi⟩ := mem_sdiff.mp (mem_sdiff.mp hx).1
  have ha := mem_germs.mp hg
  let S : Finset Flag := {x,W.rot x}
  have hs : S ⊆ fanAt P x.l := insert_subset (mem_fanAt.mpr ⟨rfl,ha.2⟩)
    (singleton_subset_iff.mpr (mem_fanAt.mpr ⟨rfl,(W.rotAt ha).2⟩))
  have hd : S.card = 2 := by simp [S,W.rot_ne ha]
  have hh : ∀ y ∈ S, ¬ W.system.Patch (W.cross y).l := by
    intro y hy h
    simp only [S,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact hi (W.left_patch ha h).1
    exact hi (W.right_patch ha h).1
  have := W.ports_limit ha hs hh (by omega)
  omega

lemma exceptional_ports (hx : x ∈ fans P (exceptions P)) :
    (W.ports (W.cross x).l).card ≤ 3 := by
  obtain ⟨he,hp⟩ := mem_fans.mp hx
  obtain ⟨hl,hn⟩ := mem_sdiff.mp he
  have ha := W.crossAt (x := x) ⟨hl,hp⟩
  by_cases ht : (W.cross x).l ∈ rich P 3
  · obtain ⟨y,hy,e⟩ := W.unturn ha ht
    have hv : y.l = (W.cross x).l := by rw [← W.rot_l y,e]
    have hu : W.T y = x := by rw [T,e,cross_cross]
    let S : Finset Flag := {y,W.rot y,W.rot (W.rot y)}
    have hs : S ⊆ fanAt P y.l := insert_subset (mem_fanAt.mpr ⟨rfl,hy.2⟩)
      (insert_subset (mem_fanAt.mpr ⟨rfl,(W.rotAt hy).2⟩)
        (singleton_subset_iff.mpr (mem_fanAt.mpr ⟨rfl,(W.rotAt (W.rotAt hy)).2⟩)))
    have hd : S.card = 3 := by
      simp [S,W.rot_ne hy,W.rot_skip hy (hv.symm ▸ ht),W.rot_ne (W.rotAt hy)]
    have hh : ∀ z ∈ S, ¬ W.system.Patch (W.cross z).l := by
      intro z hz h
      apply hn
      rw [← hu]
      simp only [S,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · exact (W.left_patch hy h).2
      · exact h.1.1
      exact (W.right_patch (W.rotAt hy) h).2
    rw [← hv]
    have := W.ports_limit hy hs hh (by omega)
    omega
  simp [ports,ht]

/-- Oriented edges leaving a bad patch and entering a good one. -/
def boundary := (fans P W.rough).filter fun y => W.system.Patch (W.cross y).l

lemma boundary_limit (h : Competitive P) (hn : 4 ≤ P.card) :
    W.boundary.card ≤ 36*P.card := by
  let U := W.openCorners
  let D := fans P (exceptions P)
  let B := U.biUnion fun y => W.ports y.l
  let C := D.biUnion fun y => W.ports (W.cross y).l
  have hb : B.card ≤ U.card * 4 := card_biUnion_le.trans
    ((sum_le_card_nsmul U _ 4 (fun _ hy => W.open_ports hy)).trans (by simp))
  have hc : C.card ≤ D.card * 3 := card_biUnion_le.trans
    ((sum_le_card_nsmul D _ 3 (fun _ hy => W.exceptional_ports hy)).trans (by simp))
  have hs : W.boundary ⊆ B ∪ C := by
    intro y hy
    obtain ⟨hy,hp⟩ := mem_filter.mp hy
    obtain ⟨hr,ha⟩ := mem_fans.mp hy
    have ht : y.l ∈ rich P 3 := by
      have h₁ := W.crossAt (x := y) ⟨(mem_filter.mp hr).1,ha⟩
      have h₂ : (W.cross (W.cross y)).l ∈ rich P 3 := hp.2 _ rfl h₁
      simpa using h₂
    have h₃ : y ∈ W.ports y.l := mem_filter.mpr ⟨mem_fanAt.mpr ⟨rfl,ha⟩,ht,hp⟩
    have h₄ := (Competitive.rough_cases W hn hr (fun e => (mem_sdiff.mp e).2 ht)).2
    rcases mem_union.mp h₄ with h₅|h₅
    · obtain ⟨x,hx,e⟩ := mem_image.mp h₅
      exact mem_union_left _ (mem_biUnion.mpr ⟨x,hx,e.symm ▸ h₃⟩)
    obtain ⟨x,hx,e⟩ := mem_image.mp h₅
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,by rw [e]; exact h₃⟩)
  have := (card_le_card hs).trans (card_union_le _ _)
  have hu : U.card ≤ 6*P.card := h.open_bound W
  have hd : D.card ≤ 4*P.card := h.exceptional_flags
  omega

end Orchard.Sweep
