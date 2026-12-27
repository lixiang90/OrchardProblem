module

public import Orchard.Blocked

/-! Account for a direction going from an ordinary crossing to a triple
which is already irregular. The adjacent triangles at the ordinary
crossing give one or two unblocked directions at the triple. -/
@[expose] public section
noncomputable section
namespace Orchard.Sweep
open Finset
open scoped Classical
variable {P : Finset Point} (W : Sweep P) {x : Flag} {l : Flat}

lemma link_inside (h : x ∈ W.links) : x ∈ W.interior := by
  have ha := W.link_fan h
  have hr := (mem_filter.mp h).2
  obtain ⟨y,hy,e⟩ := W.unturn (W.crossAt ha) hr.1
  have ht : W.T y = x := by rw [T,e,cross_cross]
  have h' : W.system.Regular y.l := by rwa [← e] at hr
  have he : W.rot (W.T (W.T y)) = W.cross y := W.regular_face hy h'
  have hl : (W.T (W.T y)).l = (W.cross y).l := by rw [← W.rot_l (W.T (W.T y)),he]
  have hi : y ∈ W.interior := by
    refine mem_filter.mpr ⟨mem_germs.mpr hy,closed_iff.mp he,
      (h'.ne (x := W.rot y) rfl (W.rotAt hy)).symm,?_,?_⟩
    · rw [hl]
      exact fun e => W.rot_ne hy (h'.inj (y := W.rot y) rfl rfl hy (W.rotAt hy) e.symm)
    rw [hl]
    exact h'.ne rfl hy
  rw [← ht]
  exact W.interior_next (Subset.refl _) (mem_image_of_mem _ hi)

lemma link_prev (ha : Flag.At P x) (h : W.rot x ∈ W.links) : x ∈ W.interior := by
  have h₁ : W.T x ∈ W.interior := by
    have hr : W.system.Regular (W.T x).l := (mem_filter.mp h).2
    have he : W.rot (W.T (W.T (W.T x))) = W.cross (W.T x) :=
      W.regular_face (W.TAt ha) hr
    have hl : (W.T (W.T (W.T x))).l = (W.cross (W.T x)).l := by
      rw [← W.rot_l (W.T (W.T (W.T x))),he]
    have hy := W.TAt ha
    refine mem_filter.mpr ⟨mem_germs.mpr hy,closed_iff.mp he,
      (hr.ne (x := W.rot (W.T x)) rfl (W.rotAt hy)).symm,?_,?_⟩
    · rw [hl]
      exact fun e => W.rot_ne hy (hr.inj (y := W.rot (W.T x)) rfl rfl hy (W.rotAt hy) e.symm)
    rw [hl]
    exact hr.ne rfl hy
  have hi := W.interior_next (Subset.refl _) (mem_image_of_mem _ h₁)
  have hj := W.interior_next (Subset.refl _) (mem_image_of_mem _ hi)
  rwa [Tinj (W.TAt (W.TAt (W.TAt ha))) ha (mem_filter.mp h₁).2.1] at hj

lemma linked_end (ht : l ∈ rich P 2) (hx : x ∈ atLine W.links l) {y : Flag}
    (hy : y ∈ atLine W.ends l) : y = x.o := by
  obtain ⟨h,e⟩ := mem_filter.mp hx
  subst l
  have ha := W.link_fan h
  obtain ⟨hy,e⟩ := mem_filter.mp hy
  have he : W.rot (W.rot x.o) = x := by rw [W.rot2 ha.o' ht,Flag.oo]
  rcases W.four_flags ha ht (mem_ends.mp hy).1 e with hh|hh|hh|hh
  · exact (W.not_interior (hh ▸ hy) (W.link_inside h)).elim
  · exact hh
  · exact (W.before_end (hh ▸ hy) (W.link_inside h)).elim
  rw [hh,← show W.rot x.o = (W.rot x).o from W.system.ro x] at hy
  exact (W.not_interior hy (W.link_prev (W.rotAt ha.o') (by rwa [he]))).elim

lemma left_free (ha : Flag.At P x) (hi : x ∈ W.interior) (ht : (W.T x).l ∈ rich P 3) :
    W.T (W.T x) ∈ W.free (W.cross x).l := by
  have e : W.rot (W.T (W.T x)) = W.cross x := closed_iff.mpr (mem_filter.mp hi).2.1
  have hl : (W.T (W.T x)).l = (W.cross x).l := by rw [← W.rot_l (W.T (W.T x)),e]
  refine mem_filter.mpr ⟨mem_fanAt.mpr ⟨hl,by rw [← hl]; exact (W.TAt (W.TAt ha)).2⟩,?_⟩
  rw [show W.cross (W.T (W.T x)) = W.rot (W.T x) by rw [T,cross_cross],rot_l]
  exact ⟨ht,(mem_filter.mp hi).2.2.2.1⟩

lemma right_free (ha : Flag.At P x) (ht : x.l ∈ rich P 2) (hi : W.rot x.o ∈ W.interior)
    (hv : (W.T x.o).l ∈ rich P 3) : W.rot (W.cross x) ∈ W.free (W.cross x).l := by
  have he : W.T (W.rot x.o) = W.cross x := by rw [T,W.rot2 ha.o' ht,Flag.oo]
  have e : W.rot (W.T (W.T (W.rot x.o))) = W.cross (W.rot x.o) :=
    closed_iff.mpr (mem_filter.mp hi).2.1
  have hl : (W.T (W.T (W.rot x.o))).l = (W.T x.o).l := by
    rw [← W.rot_l (W.T (W.T (W.rot x.o))),e]
    rfl
  refine mem_filter.mpr ⟨mem_fanAt.mpr ⟨rfl,(W.rotAt (W.crossAt ha)).2⟩,?_⟩
  change (W.T (W.cross x)).l ∈ rich P 3 ∧ (W.T (W.cross x)).l ≠ (W.cross x).l
  rw [← he]
  exact ⟨hl.symm ▸ hv,(mem_filter.mp hi).2.2.2.1.symm⟩

lemma front_bound (ht : l ∈ rich P 2)
    (h : ∀ y : Flag, Flag.At P y → y.l = l → (W.cross y).l ∈ rich P 3)
    (hu : (atLine W.openCorners l).card ≤ 1) :
    let r := (atLine W.links l).card
    let u := (atLine W.openCorners l).card
    (4-r)*(if u = 0 then 9 else 6) ≤ W.front l := by
  let S := fanAt P l \ atLine W.links l
  let k := if (atLine W.openCorners l).card = 0 then 9 else 6
  have lower (y) (hy : y ∈ S) : k ≤ W.discount y := by
    obtain ⟨hy,n⟩ := mem_sdiff.mp hy
    obtain ⟨e,hp⟩ := mem_fanAt.mp hy
    subst l
    have ha : Flag.At P y := ⟨(mem_rich.mp ht).1,hp⟩
    have hr : ¬W.system.Regular (W.cross y).l := by
      intro hh
      have hn : y.l ∉ rich P 3 := fun h => by
        have := (mem_rich.mp h).2
        have := (mem_rich.mp ht).2
        omega
      exact n (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_fans.mpr
        ⟨mem_sdiff.mpr ⟨ha.1,hn⟩,hp⟩,hh⟩,rfl⟩)
    have mem (z) (hz : Flag.At P z) (e : z.l = y.l) (n : z ∉ W.interior) :
        z ∈ atLine W.openCorners y.l := by
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_germs.mpr hz,n⟩,?_⟩,e⟩
      intro he
      have hh := h z hz e
      rw [(mem_ends.mp he).2,e] at hh
      have := (mem_rich.mp hh).2
      have := (mem_rich.mp ht).2
      omega
    have hb := h y ha rfl
    have h₁ := W.left_free ha (x := y) (ht := h _ (W.rotAt ha) rfl)
    have h₂ := W.right_free ha ht (hv := h _ (W.rotAt ha.o') rfl)
    have ne : W.rot y.o ≠ y := fun e =>
      (W.spec ha.o'.1 ha.o'.2).ne ha.o'.1 (congrArg Flag.p e.symm)
    have hg : 1 ≤ (W.free (W.cross y).l).card := by
      by_cases hy : y ∈ W.interior
      · exact card_pos.mpr ⟨_,h₁ hy⟩
      by_cases hz : W.rot y.o ∈ W.interior
      · exact card_pos.mpr ⟨_,h₂ hz⟩
      exact (ne (card_le_one.mp hu _ (mem _ (W.rotAt ha.o') rfl hz) _ (mem _ ha rfl hy))).elim
    have hj (hu' : (atLine W.openCorners y.l).card = 0) : 2 ≤ (W.free (W.cross y).l).card := by
      have hy : y ∈ W.interior := by_contra fun n => (card_pos.mpr ⟨_,mem _ ha rfl n⟩).ne' hu'
      have hz : W.rot y.o ∈ W.interior :=
        by_contra fun n => (card_pos.mpr ⟨_,mem _ (W.rotAt ha.o') rfl n⟩).ne' hu'
      apply one_lt_card.mpr
      refine ⟨_,h₁ hy,_,h₂ hz,?_⟩
      intro e
      have eq : W.rot (W.T (W.T y)) = W.cross y := closed_iff.mpr (mem_filter.mp hy).2.1
      rw [e] at eq
      exact W.rot_skip (W.crossAt ha) hb eq.symm
    simp only [k,discount,ht,hb,hr,not_false_eq_true,and_self,ite_true]
    split_ifs <;> omega
  have hb : (atLine W.links l).card + S.card ≥ 4 := by
    have hh := card_le_card_sdiff_add_card (s := fanAt P l) (t := atLine W.links l)
    rw [card_fanAt,(mem_rich.mp ht).2] at hh
    change _ + (fanAt P l \ atLine W.links l).card ≥ 4
    omega
  have hv := sum_le_sum lower
  rw [sum_const,smul_eq_mul] at hv
  have hh := hv.trans (sum_le_sum_of_subset (show S ⊆ fanAt P l from sdiff_subset))
  exact (Nat.mul_le_mul_right k (show 4 - (atLine W.links l).card ≤ S.card by omega)).trans hh

lemma solo_sides (ht : l ∈ rich P 2) (hx : x ∈ atLine W.solo l) :
    (W.T x.o).l ∈ rich P 3 ∧ (W.T x).l ∈ rich P 3 := by
  obtain ⟨hs,e⟩ := mem_filter.mp hx
  subst l
  obtain ⟨hl,hs⟩ := mem_filter.mp hs
  have ha := W.link_fan hl
  have hr := (mem_filter.mp hl).2
  have hb := W.crossAt ha
  have hv : (W.T x.o).l ∈ rich P 3 := by
    rw [← (W.flank ha ht hr).2,rot_l]
    exact by_contra fun n => W.rot_ne hb (hs _ (W.rotAt hb) rfl n).symm
  have hu : (W.T x).l ∈ rich P 3 := by
    rw [← W.rot_l (W.T x),(W.flank ha ht hr).1]
    by_contra hn
    have he := hs _ (W.rotAt (W.rotAt hb)).o' rfl hn
    have h₁ := congrArg W.rot he
    rw [show ∀ t, W.rot (Flag.o t) = (W.rot t).o from W.system.ro,W.rot3 hb hr.1,Flag.oo] at h₁
    exact W.rot_ne hb h₁
  exact ⟨hv,hu⟩

lemma two_solo (ht : l ∈ rich P 2) (hs : 2 ≤ (atLine W.solo l).card) :
    ∀ y : Flag, Flag.At P y → y.l = l → (W.cross y).l ∈ rich P 3 := by
  obtain ⟨x,hx,z,hz,ne⟩ := one_lt_card.mp hs
  have hl := (mem_filter.mp hx).2
  subst l
  have hook (v) (h : v ∈ atLine W.solo x.l) (y : Flag) (hy : Flag.At P y) (e : y.l = x.l)
      (n : (W.cross y).l ∉ rich P 3) : y = v.o := by
    have hm := (mem_filter.mp (mem_filter.mp h).1).1
    have he := (mem_filter.mp h).2
    obtain ⟨h₁,h₂⟩ := W.solo_sides ht h
    rcases W.four_flags (W.link_fan hm) (by rwa [he]) hy (e.trans he.symm) with h|h|h|h
    · rw [h] at n
      exact (n (mem_filter.mp hm).2.1).elim
    · exact h
    · rw [h] at n
      exact (n h₂).elim
    rw [h,← show W.rot v.o = (W.rot v).o from W.system.ro v] at n
    exact (n h₁).elim
  intro y hy e
  by_contra n
  have he := (hook x hx y hy e n).symm.trans (hook z hz y hy e n)
  exact ne (by simpa using congrArg Flag.o he)

lemma ordinary_charge (h : Competitive P) (hn : 4 ≤ P.card) (ht : l ∈ rich P 2) :
    12*((atLine W.links l).card + (atLine W.solo l).card) + 8*(atLine W.ends l).card ≤
      36*(atLine W.openCorners l).card + W.front l + 48*(atLine W.spills l).card := by
  have hi : (atLine W.solo l).card ≤ (atLine W.links l).card :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have hv := W.link_four ht
  have he := W.ends_at h hn l
  rw [(mem_rich.mp ht).2] at he
  by_cases hh : (atLine W.ends l).Nonempty
  · obtain ⟨x,hx⟩ := hh
    have hu := W.ordinary_open h hn ht ⟨x,hx⟩
    have hl : (atLine W.links l).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      simpa using congrArg Flag.o ((W.linked_end ht ha hx).symm.trans (W.linked_end ht hb hx))
    by_cases hh : (atLine W.solo l).Nonempty
    · obtain ⟨y,hy⟩ := hh
      have := W.solo_ends ht hy
      omega
    rw [not_nonempty_iff_eq_empty.mp hh,card_empty]
    omega
  have he' := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hh)
  by_cases hu : 0 < (atLine W.openCorners l).card
  · have hl : (atLine W.links l).card + 2 ≤ 4 := by
      obtain ⟨x,hx⟩ := card_pos.mp hu
      obtain ⟨hx',e⟩ := mem_filter.mp hx
      subst l
      have ⟨hg,hn⟩ := mem_sdiff.mp (mem_sdiff.mp hx').1
      have ha := mem_germs.mp hg
      have sub : insert x (insert (W.rot x) (atLine W.links x.l)) ⊆ fanAt P x.l := by
        refine insert_subset (mem_fanAt.mpr ⟨rfl,ha.2⟩)
          (insert_subset (mem_fanAt.mpr ⟨rfl,(W.rotAt ha).2⟩) ?_)
        intro y hy
        obtain ⟨hy,e⟩ := mem_filter.mp hy
        exact mem_fanAt.mpr ⟨e,by rw [← e]; exact (W.link_fan hy).2⟩
      have no : x ∉ atLine W.links x.l := fun h => hn (W.link_inside (mem_filter.mp h).1)
      have no' : W.rot x ∉ atLine W.links x.l :=
        fun h => hn (W.link_prev ha (mem_filter.mp h).1)
      have := card_le_card sub
      rw [card_insert_of_notMem (by simpa only [mem_insert] using
        (not_or.mpr ⟨W.rot_ne ha,no⟩)),card_insert_of_notMem no',card_fanAt,(mem_rich.mp ht).2] at this
      omega
    by_cases h₁ : 2 ≤ (atLine W.solo l).card
    · by_cases h₂ : (atLine W.openCorners l).card ≤ 1
      · have hh := W.front_bound ht (W.two_solo ht h₁) h₂
        dsimp only at hh
        rw [ite_eq_right (by omega)] at hh
        omega
      omega
    omega
  by_cases hp : (atLine W.spills l).card = 0
  · have hi (y : Flag) (hy : Flag.At P y) (e : y.l = l) : y ∈ W.interior := by
      by_contra no
      have n : y ∉ W.ends := fun h => hh ⟨y,mem_filter.mpr ⟨h,e⟩⟩
      exact hu (card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨mem_germs.mpr hy,no⟩,n⟩,e⟩⟩)
    have hq : W.square l := by
      intro y hy e
      refine ⟨hi y hy e,?_⟩
      by_contra no
      have h₂ : (W.cross y).l ∉ rich P 2 := fun hd =>
        W.double_gap hy (by rwa [e]) hd (fun z hz eq => hi z hz (eq.trans e))
      have hg := W.crossAt hy
      have hj : W.cross y ∈ higher P := mem_sdiff.mpr ⟨mem_fans.mpr
        ⟨mem_sdiff.mpr ⟨hg.1,no⟩,hg.2⟩,fun h => h₂ (mem_fans.mp h).1⟩
      have hx : y ∈ atLine W.spills l := mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_fans.mpr ⟨by rw [e]; exact ht,hy.2⟩,hj⟩,e⟩
      exact (card_pos.mpr ⟨_,hx⟩).ne' hp
    have hl : (atLine W.links l).card ≤ 1 := W.square_one ht hq
    have hf := W.front_bound ht (fun _ hy e => (hq _ hy e).2) (by omega)
    dsimp only at hf
    rw [ite_eq_left (by omega)] at hf
    omega
  omega

end Orchard.Sweep
