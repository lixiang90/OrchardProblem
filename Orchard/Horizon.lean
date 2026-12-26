module

public import Orchard.Sparse

/-! Each inner sector with two ends uses an adjacent pair in the
global slope order. The same pair cannot be used at the other end. -/
@[expose] public section
noncomputable section
namespace Orchard.Sweep
open Finset
open scoped Classical
variable {P : Finset Point} (W : Sweep P) {x : Flag}

lemma end_order (he : x ∈ W.ends) {r : Point} (hr : r ∈ P) (u : Bool)
    (hlt : W.k u x.p < W.k u r) :
    W.h x.dir u x.l x.p ≤ W.h x.dir u x.l r := by
  obtain ⟨⟨hl,hp⟩,he⟩ := mem_ends.mp he
  have hn : x.p ≠ r := fun e => hlt.ne (congrArg _ e)
  have hj := join_mem (mem_onLine.mp hp).1 hr hn
  have hx : x.p ∈ joinPair (x.p,r) := left_mem_affineSpan_pair _ _ _
  have ht := no_step hl hp (cross_none.mp he) hj hx
  have hq := (W.at_iff hj hx x.dir u (q := r)).mpr (right_mem_affineSpan_pair _ _ _)
  have h₁ := W.diff x.dir u (joinPair (x.p,r)) x.l x.p
  have h₂ := W.diff x.dir u (joinPair (x.p,r)) x.l r
  have := mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.mpr ht)
  linarith only [this,h₁,h₂,hq]

lemma lost_gap (hx : x ∈ W.lost) :
    W.X x.p < W.X (W.rot x).p ∧
    ∀ r ∈ P, W.X x.p < W.X r → W.X (W.rot x).p ≤ W.X r := by
  obtain ⟨he,hu,hf⟩ := mem_filter.mp hx
  have ha := (mem_ends.mp he).1
  have hg := (W.spec ha.1 ha.2).gap hu
  refine ⟨hg.1,?_⟩
  intro r hr hlt
  by_contra! hlt'
  have hl := W.end_order he hr true hlt
  have hh := W.end_order hf hr false (by simpa [k,sign] using hlt')
  rw [rot_dir hu,rot_l] at hh
  have eq := (W.at_iff ha.1 (mem_onLine.mp ha.2).2 x.dir true (q := (W.rot x).p)).mpr
    (mem_onLine.mp (W.rotAt ha).2).2
  have hv : W.h x.dir true x.l r ≤ W.h x.dir true x.l (W.rot x).p := by
    simpa only [h,sign,ite_true,Bool.false_eq_true,ite_false,neg_le_neg_iff] using hh
  have hr' := (W.at_iff ha.1 (mem_onLine.mp ha.2).2 x.dir true (q := r)).mp
    (le_antisymm (hv.trans eq.le) hl)
  exact hlt'.not_ge (hg.2 _ (mem_onLine.mpr ⟨hr,hr'⟩) hlt)

lemma two_ends (hx : x ∈ W.ends) (hy : x.o ∈ W.ends) : P ⊆ onLine P x.l := by
  obtain ⟨ha,he⟩ := mem_ends.mp hx
  intro p hp
  by_cases e : p = x.p
  · exact e.symm ▸ ha.2
  have hj := join_mem (mem_onLine.mp ha.2).1 hp (Ne.symm e)
  have h₁ := no_step ha.1 ha.2 (cross_none.mp he) hj (left_mem_affineSpan_pair _ _ _)
  have h₂ := no_step ha.o'.1 ha.o'.2 (cross_none.mp (mem_ends.mp hy).2) hj
    (left_mem_affineSpan_pair _ _ _)
  change W.t (!x.dir) _ ≤ W.t (!x.dir) _ at h₂
  rw [t_not,t_not,neg_le_neg_iff] at h₂
  have hm := tie hj ha.1 (left_mem_affineSpan_pair _ _ _) (mem_onLine.mp ha.2).2
    (le_antisymm h₁ h₂)
  exact mem_onLine.mpr ⟨hp,by rw [← hm]; exact right_mem_affineSpan_pair _ _ _⟩

lemma no_double_end (h : Competitive P) (hn : 4 ≤ P.card)
    (hx : x ∈ W.ends) : x.o ∉ W.ends := by
  intro hy
  have hh := card_le_card (W.two_ends hx hy)
  have hl := (mem_ends.mp hx).1.1
  have he : x.l ∈ exceptions P := mem_sdiff.mpr ⟨hl,fun h => by
    have := (mem_rich.mp h).2; omega⟩
  have hb := (single_le_sum (f := weight P) (fun _ _ => Nat.zero_le _) he)
  rw [weight,offDiag_card] at hb
  have := h.budget
  have := Nat.mul_le_mul_right (onLine P x.l).card (hn.trans hh)
  omega

lemma lost_limit (h : Competitive P) (hn : 4 ≤ P.card) : W.lost.card + 1 ≤ P.card := by
  obtain ⟨a,ha,hm⟩ := exists_max_image P W.X (card_pos.mp (by omega))
  suffices W.lost.card ≤ (P.erase a).card by rw [card_erase_of_mem ha] at this; omega
  have atEnd (y : Flag) (hy : y ∈ W.lost) := (mem_ends.mp (mem_filter.mp hy).1).1
  have pt (y : Flag) (hy : y ∈ W.lost) := (mem_onLine.mp (W.rotAt (atEnd y hy)).2).1
  apply card_le_card_of_injOn Flag.p
  · intro y hy
    exact mem_erase.mpr ⟨fun e => (W.lost_gap hy).1.not_ge
      ((hm _ (pt y hy)).trans (congrArg W.X e.symm).le),
      (mem_onLine.mp (atEnd y hy).2).1⟩
  intro y hy z hz e
  obtain ⟨ya,yb⟩ := W.lost_gap hy
  obtain ⟨za,zb⟩ := W.lost_gap hz
  rw [← e] at za zb
  have eq := W.inj (pt y hy) (pt z hz)
    (le_antisymm (yb _ (pt z hz) za) (zb _ (pt y hy) ya))
  have ne : y.p ≠ (W.rot y).p := fun he => ya.ne (congrArg _ he)
  have ey := join_eq (atEnd y hy).1 (mem_onLine.mp (atEnd y hy).2).2
    (mem_onLine.mp (W.rotAt (atEnd y hy)).2).2 ne
  rw [e,eq] at ey
  have ez := join_eq (atEnd z hz).1 (mem_onLine.mp (atEnd z hz).2).2
    (mem_onLine.mp (W.rotAt (atEnd z hz)).2).2 (by rwa [← e,← eq])
  rcases same_germ (ez.symm.trans ey) e.symm with rfl|rfl
  · rfl
  exact (W.no_double_end h hn (mem_filter.mp hy).1 (mem_filter.mp hz).1).elim

lemma all_ends (hn : 4 ≤ P.card) : W.ends.card = 2*P.card := by
  have hh : P ×ˢ (univ : Finset Bool) ⊆ W.ends.image (fun x : Flag => (x.p,x.dir)) := by
    rintro ⟨p,d⟩ hp
    have ha := (mem_product.mp hp).1
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (P.erase p).card by rw [card_erase_of_mem ha]; omega)
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    let S := (spanned P).filter fun l => p ∈ l
    obtain ⟨l,hl,hm⟩ := exists_max_image S (W.t d) ⟨_,
      mem_filter.mpr ⟨join_mem ha hq hne.symm,left_mem_affineSpan_pair _ _ _⟩⟩
    obtain ⟨hl,hp⟩ := mem_filter.mp hl
    refine mem_image.mpr ⟨⟨l,p,d⟩,mem_ends.mpr ⟨⟨hl,mem_onLine.mpr ⟨ha,hp⟩⟩,
      cross_none.mpr ?_⟩,rfl⟩
    rintro ⟨b,hb⟩
    exact hb.lt.not_ge (hm b (mem_filter.mpr ⟨hb.dst.1,(mem_onLine.mp hb.dst.2).2⟩))
  have := (card_le_card hh).trans card_image_le
  rw [card_product,card_univ,Fintype.card_bool,mul_comm] at this
  exact le_antisymm W.card_ends this

lemma horizon (h : Competitive P) (hn : 4 ≤ P.card) :
    W.openCorners.card + 3 ≤ P.card + 4*N P 2 := by
  have hh : 6*(spanned P).card ≤ (germs P).card + 2*N P 2 := by
    have ht : ∀ l ∈ spanned P, 6 ≤
        2 * (onLine P l).card + (if l ∈ rich P 2 then 2 else 0) := by
      intro l hl
      have := size hl
      simp only [mem_rich,hl,true_and]
      split <;> omega
    have he := sum_le_sum ht
    rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
      inter_eq_right.mpr (show rich P 2 ⊆ spanned P from filter_subset _ _),
      sum_const,smul_eq_mul,← card_fans] at he
    simpa only [mul_comm 6,mul_comm 2,N,germs] using he
  have := W.live_account
  have := W.lost_limit h hn
  have := W.all_ends hn
  have := W.card_outer
  have := W.matched_lower
  have := W.interior_lower
  have := W.corner_count
  omega

end Orchard.Sweep
