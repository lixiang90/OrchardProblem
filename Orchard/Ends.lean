module

public import Orchard.Count

/-! Endpoint accounting. In one direction at a crossing with k wires,
e ends lose at most e-1 inner sectors when e is positive. -/
@[expose] public section
noncomputable section
namespace Orchard.Sweep
open Finset
open scoped Classical
variable {P : Finset Point} (W : Sweep P) {x : Flag}

lemma lost_local (l : Flat) (d : Bool) :
    let L := W.lost.filter (fun x => x.l = l ∧ x.dir = d)
    let E := W.ends.filter (fun x => x.l = l ∧ x.dir = d)
    3*L.card ≤ 2*E.card + ((onLine P l).card - 3) := by
  intro L E
  rcases E.eq_empty_or_nonempty with he|he
  · have hl : L ⊆ E := by
      intro x hx
      obtain ⟨hx,hm⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,hm⟩
    have := card_le_card hl
    rw [he,card_empty] at this
    omega
  obtain ⟨x,hx,hm⟩ := exists_max_image E (fun x => W.X x.p) he
  have ht : L ⊂ E := by
    constructor
    · intro y hy
      obtain ⟨hy,hw⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨(mem_filter.mp hy).1,hw⟩
    intro h
    obtain ⟨hl,ha,hd⟩ := mem_filter.mp (h hx)
    obtain ⟨he,hn,hr⟩ := mem_filter.mp hl
    have hp := (mem_ends.mp he).1
    have hug : W.X x.p < W.X (W.rot x).p := ((W.spec hp.1 hp.2).gap hn).1
    exact hug.not_ge (hm _ (mem_filter.mpr ⟨hr,by rw [rot_l,ha],by rw [rot_dir hn,hd]⟩))
  have hu : E.card ≤ (onLine P l).card := by
    apply card_le_card_of_injOn Flag.p
    · intro y hy
      obtain ⟨hy,h',_⟩ := mem_filter.mp hy
      rw [← h']
      exact (mem_ends.mp hy).1.2
    rintro ⟨a,p,b⟩ ha ⟨c,q,f⟩ hb e
    obtain ⟨_,ha,hd⟩ := mem_filter.mp ha
    obtain ⟨_,hb,hf⟩ := mem_filter.mp hb
    change p = q at e
    change a = l at ha
    change c = l at hb
    change b = d at hd
    change f = d at hf
    rw [ha,hb,hd,hf,e]
  have := card_lt_card ht
  omega

lemma two_dirs (S : Finset Flag) (l : Flat) :
    (S.filter (fun x => x.l = l ∧ x.dir = true)).card +
      (S.filter (fun x => x.l = l ∧ x.dir = false)).card =
      (S.filter (fun x => x.l = l)).card := by
  simpa only [filter_filter,Bool.not_eq_true] using
    (card_filter_add_card_filter_not (s := S.filter fun x => x.l = l) (fun x => x.dir = true))

lemma loss_estimate : 3*W.lost.card + 6*(spanned P).card ≤
    2*W.ends.card + (germs P).card + 2*N P 2 := by
  have hs (l : Flat) (hl : l ∈ spanned P) :
      3*(W.lost.filter fun x => x.l = l).card + 6 ≤
      2*(W.ends.filter fun x => x.l = l).card + 2*(onLine P l).card +
      (if l ∈ rich P 2 then 2 else 0) := by
    have hh := W.lost_local l true
    have hv := W.lost_local l false
    have := two_dirs W.ends l
    have := two_dirs W.lost l
    have := size hl
    simp only [mem_rich,hl,true_and]
    split <;> omega
  have he : Set.MapsTo Flag.l (W.ends : Set Flag) (spanned P) :=
    fun _ hx => (mem_ends.mp hx).1.1
  have hl : Set.MapsTo Flag.l (W.lost : Set Flag) (spanned P) :=
    fun _ hx => he (mem_filter.mp hx).1
  have hu := sum_le_sum hs
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    ← card_eq_sum_card_fiberwise hl,← card_eq_sum_card_fiberwise he,
    sum_const,smul_eq_mul,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr (show rich P 2 ⊆ spanned P from filter_subset _ _),
    sum_const,smul_eq_mul,← card_fans] at hu
  unfold N germs
  omega

/-- Sectors outside the counted triangles with a finite first side. -/
def openCorners := (germs P \ W.interior) \ W.ends

lemma corner_count : W.openCorners.card + W.interior.card + W.ends.card =
    (germs P).card := by
  have h₁ : W.interior ⊆ germs P := filter_subset _ _
  have h₂ : W.ends ⊆ germs P \ W.interior := by
    intro x hx
    obtain ⟨ha,he⟩ := mem_ends.mp hx
    refine mem_sdiff.mpr ⟨mem_germs.mpr ha,?_⟩
    intro hi
    obtain ⟨_,h₃,_,_,n⟩ := mem_filter.mp hi
    have e : W.cross x = W.rot (W.T (W.T x)) := by
      have hh := congrArg W.cross h₃
      change W.cross (W.cross _) = W.cross x at hh
      rw [cross_cross] at hh
      exact hh.symm
    rw [e,rot_l] at he
    exact n he
  have := card_sdiff_add_card_eq_card h₁
  have := card_sdiff_add_card_eq_card h₂
  unfold openCorners
  omega

lemma finite_corner {l : Flat} (ht : l ∈ rich P 3) (hn : 4 ≤ P.card)
    (h : ¬ W.system.Regular l) : ∃ x ∈ W.openCorners, x.l = l := by
  by_contra! no
  have keep {x : Flag} (hx : Flag.At P x) (hl : x.l = l)
      (he : (W.cross x).l ≠ x.l) : x ∈ W.interior := by
    by_contra hi
    exact no x (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_germs.mpr hx,hi⟩,
      fun he' => he (mem_ends.mp he').2⟩) hl
  have back {x : Flag} (hx : Flag.At P x) (hl : x.l = l)
      (he : (W.cross (W.rot x)).l = (W.rot x).l) : (W.cross x).l = x.l := by
    by_contra n
    have hh := (mem_filter.mp (keep hx hl n)).2.2.1
    exact hh (he.trans (W.rot_l x)).symm
  apply h
  refine ⟨ht,?_⟩
  intro x hl hx
  suffices he : (W.cross x).l ≠ x.l from ⟨he,(mem_filter.mp (W.interior_closed (keep hx hl he))).2⟩
  intro he
  have hr : W.rot (W.rot (W.rot x.o)) = x := by
    rw [W.rot3 hx.o' (by rw [Flag.ol,hl]; exact ht), Flag.oo]
  have he' : (W.cross x.o).l = x.o.l := by
    apply back hx.o' hl
    apply back (W.rotAt hx.o') hl
    apply back (W.rotAt (W.rotAt hx.o')) hl
    rw [hr,he]
  have hsub : P ⊆ onLine P l := by
    intro p hp
    rw [← hl]
    by_cases e : p = x.p
    · exact e.symm ▸ hx.2
    have hj := join_mem (mem_onLine.mp hx.2).1 hp (Ne.symm e)
    have h₁ := no_step hx.1 hx.2 (cross_none.mp he) hj (left_mem_affineSpan_pair _ _ _)
    have h₂ := no_step hx.o'.1 hx.o'.2 (cross_none.mp he') hj (left_mem_affineSpan_pair _ _ _)
    change W.t (!x.dir) _ ≤ W.t (!x.dir) _ at h₂
    rw [t_not,t_not,neg_le_neg_iff] at h₂
    have hm := tie hj hx.1 (left_mem_affineSpan_pair _ _ _) (mem_onLine.mp hx.2).2
      (le_antisymm h₁ h₂)
    exact mem_onLine.mpr ⟨hp,by rw [← hm]; exact right_mem_affineSpan_pair _ _ _⟩
  have := card_le_card hsub
  have := (mem_rich.mp ht).2
  omega

end Orchard.Sweep
