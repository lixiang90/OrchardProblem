module

public import Orchard.Diagonal
public import Orchard.Components

/-! All point sets on a cubic satisfy the conjectured bound for n ≥ 20,
including singular points and reducible cubics. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical
variable {P A : Finset Point} {F : CubicForm} {p : Point}

lemma unused_point (hp : p ∈ P) (hn : 3 ≤ P.card)
    (h : ∀ l ∈ rich P 3, p ∉ l) : N P 3 ≤ orchardNumber P.card := by
  have hs : rich P 3 ⊆ rich (P.erase p) 3 := by
    intro l hl
    have eq : onLine (P.erase p) l = onLine P l := by
      ext x
      simp only [mem_onLine,mem_erase]
      exact ⟨fun a => ⟨a.1.2,a.2⟩,fun a => ⟨⟨fun e => h l hl (e ▸ a.2),a.1⟩,a.2⟩⟩
    have hc := (congrArg card eq).trans (mem_rich.mp hl).2
    exact mem_rich.mpr ⟨mem_spanned_of_two (mem_rich.mp hl).1
      (by omega : 1 < (onLine (P.erase p) l).card),hc⟩
  have ht : N P 3 ≤ N (P.erase p) 3 := card_le_card hs
  have he := card_erase_add_one hp
  have hb := general_bound (P.erase p)
  have hh : 6*N (P.erase p) 3 + (P.erase p).card ≤
      (P.erase p).card*(P.erase p).card := by
    have := Nat.mul_le_mul_right (P.erase p).card (show 1 ≤ (P.erase p).card by omega)
    omega
  rw [floor_iff hn,← he]
  nlinarith only [ht,hh]

lemma singular_unused (hi : F.irred) (hall : onCubic P F = P)
    (hp : p ∈ P) (hs : ¬ F.smooth p) : ∀ l ∈ rich P 3, p ∉ l := by
  have hz (q) (hq : q ∈ P) : F.eval (liftPt q) = 0 :=
    (mem_filter.mp (show q ∈ onCubic P F by rwa [hall])).2
  have hd (v : Hom) : polar F (liftPt p) v = 0 := by_contra fun e => hs ⟨v,e⟩
  intro l hl hpl
  have hh := (mem_rich.mp hl).2
  have hc := card_erase_add_one (mem_onLine.mpr ⟨hp,hpl⟩ : p ∈ onLine P l)
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp
    (show 1 < ((onLine P l).erase p).card by omega)
  obtain ⟨nx,hx⟩ := mem_erase.mp hx
  obtain ⟨ny,hy⟩ := mem_erase.mp hy
  obtain ⟨hx,hxl⟩ := mem_onLine.mp hx
  obtain ⟨hy,hyl⟩ := mem_onLine.mp hy
  have he := join_eq (mem_rich.mp hl).1 hpl hxl nx.symm
  obtain ⟨s,t,hy'⟩ := mem_iff_spans.mp (show y ∈ joinPair (p,x) by rwa [he])
  have ns : s ≠ 0 := by
    intro e
    rw [e,zero_smul,zero_add] at hy'
    exact hxy (lift_cancel hy').symm
  have nt : t ≠ 0 := by
    intro e
    rw [e,zero_smul,add_zero] at hy'
    exact ny (lift_cancel hy')
  have h₁ := hz y hy
  rw [hy',expand_cubic,hz p hp,hz x hx,hd] at h₁
  have hx' : polar F (liftPt x) (liftPt p) = 0 := by
    simpa only [mul_zero,add_zero,zero_add,mul_eq_zero,ns,nt,not_false_eq_true,
      false_or,pow_eq_zero_iff (by decide : 2 ≠ 0)] using h₁
  obtain ⟨a,b,h⟩ := hi (liftPt p) (liftPt x) (lift_nonzero _)
    (fun _ e => nx (lift_cancel e))
  apply h
  rw [expand_cubic,hz p hp,hz x hx,hd,hx']
  ring

lemma line_spans {l : Flat} (hl : IsLine l) (h : ∀ p ∈ A, p ∈ l) :
    (spanned A).card ≤ 1 := by
  obtain ⟨a,b,n,rfl⟩ := hl
  have hs : joinPair (a,b) ∈ spanned ({a,b} : Finset Point) := join_mem (by simp) (by simp) n
  apply card_le_one.mpr
  have he : ∀ k ∈ spanned A, k = joinPair (a,b) := by
    rintro k hk
    obtain ⟨⟨x,y⟩,hh,rfl⟩ := mem_image.mp hk
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hh
    exact join_eq hs (h x hx) (h y hy) ne
  exact fun _ hk _ hj => (he _ hk).trans (he _ hj).symm

lemma two_lines {l m : Flat} (hl : IsLine l) (hm : IsLine m)
    (hc : ∀ p ∈ A, p ∈ l ∨ p ∈ m) : N A 3 ≤ 2 := by
  have hs : rich A 3 ⊆ spanned (onLine A l) ∪ spanned (onLine A m) := by
    intro k hk
    have hi : onLine A k ⊆ onLine (onLine A l) k ∪ onLine (onLine A m) k := by
      intro x hx
      obtain ⟨ha,hk⟩ := mem_onLine.mp hx
      rcases hc x ha with h|h
      · exact mem_union_left _ (mem_onLine.mpr ⟨mem_onLine.mpr ⟨ha,h⟩,hk⟩)
      exact mem_union_right _ (mem_onLine.mpr ⟨mem_onLine.mpr ⟨ha,h⟩,hk⟩)
    have := (card_le_card hi).trans (card_union_le _ _)
    obtain ⟨hk,he⟩ := mem_rich.mp hk
    by_cases h : 1 < (onLine (onLine A l) k).card
    · exact mem_union_left _ (mem_spanned_of_two hk h)
    exact mem_union_right _ (mem_spanned_of_two hk (by omega :
      1 < (onLine (onLine A m) k).card))
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (line_spans hl (fun _ h => (mem_onLine.mp h).2))
      (line_spans hm (fun _ h => (mem_onLine.mp h).2))))

lemma split_line {l : Flat} (hl : IsLine l) (hc : N (P \ onLine P l) 3 ≤ 2) :
    8 * N P 3 ≤ P.card*P.card + 24 := by
  let A := P \ onLine P l
  have ha : A ⊆ P := sdiff_subset
  have hb : (spanned (P \ A)).card ≤ 1 := by
    apply line_spans hl
    intro p hp
    exact (mem_onLine.mp (by_contra fun hn =>
      (mem_sdiff.mp hp).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,hn⟩) : p ∈ onLine P l)).2
  have hd := sum_le_sum (s := P \ A) fun _ hp => through_double (mem_sdiff.mp hp).2
  rw [← mul_sum,sum_const,smul_eq_mul] at hd
  change N A 3 ≤ 2 at hc
  rw [← card_sdiff_add_card_eq_card ha]
  nlinarith only [mixed_lines ha,hb,hc,hd,sq_nonneg ((P \ A).card - (A.card : ℤ))]

lemma reducible_count (hi : ¬ F.irred) (hall : onCubic P F = P) :
    8 * N P 3 ≤ P.card*P.card + 24 := by
  have hz (p) (hp : p ∈ P) : F.eval (liftPt p) = 0 :=
    (mem_filter.mp (show p ∈ onCubic P F by rwa [hall])).2
  have hnot (l) (p) (hp : p ∈ P \ onLine P l) : p ∉ l :=
    fun h => (mem_sdiff.mp hp).2 (mem_onLine.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
  rcases cubic_classify F with h|⟨l,D,hl,h⟩|⟨l,m,k,hl,hm,hk,h⟩
  · exact (hi h).elim
  · apply split_line hl
    let A := P \ onLine P l
    have hs : A ⊆ onConic P D := fun x hx => mem_filter.mpr ⟨(mem_sdiff.mp hx).1,
      (h x (hz _ (mem_sdiff.mp hx).1)).resolve_left (hnot l x hx)⟩
    have he : rich A 3 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hj,he⟩ := mem_rich.mp hj
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hj
      have ha := conic_line D P _ ⟨x,y,(mem_offDiag.mp hxy).2.2,rfl⟩
      have hb : onLine A (joinPair (x,y)) ⊆ onLine (onConic P D) (joinPair (x,y)) :=
        fun _ hx => mem_onLine.mpr ⟨hs (mem_onLine.mp hx).1,(mem_onLine.mp hx).2⟩
      have := (card_le_card hb).trans ha
      omega
    change (rich A 3).card ≤ 2
    simp [he]
  apply split_line hl
  exact two_lines hm hk (fun x hx =>
    (h x (hz _ (mem_sdiff.mp hx).1)).resolve_left (hnot l x hx))

lemma near_reducible (hi : ¬ F.irred) (hn : 7*(P \ onCubic P F).card + 16 ≤ P.card) :
    N P 3 ≤ orchardNumber P.card := by
  let A := onCubic P F
  have ha : A ⊆ P := filter_subset _ _
  have hall : onCubic A F = A := by ext; simp [A,onCubic]
  have ht := reducible_count hi hall
  have hs := spanned_double (P \ A)
  have hd := sum_le_sum (s := P \ A) fun _ hp => through_double (mem_sdiff.mp hp).2
  rw [← mul_sum,sum_const,smul_eq_mul] at hd
  have he := card_sdiff_add_card_eq_card ha
  change 7*(P \ A).card + 16 ≤ P.card at hn
  have hm : 6*(P \ A).card+16 ≤ A.card := by omega
  rw [floor_iff (by omega),← he]
  obtain ⟨d,h⟩ := Nat.exists_eq_add_of_le hm
  rw [h] at ht hd ⊢
  have hb := mixed_lines ha
  nlinarith only [ht,hs,hd,hb]

theorem all_cubics (F : CubicForm) (hall : onCubic P F = P) (hn : 20 ≤ P.card) :
    N P 3 ≤ orchardNumber P.card := by
  by_cases hi : F.irred
  · by_cases hs : regularPart P F = P
    · obtain ⟨G,inst,⟨D⟩⟩ := cubic_law F hi
      have hh := D.label P
      rw [hs] at hh
      obtain ⟨C,_⟩ := hh
      exact chord_twenty C (D.torsion C.labels) hn
    obtain ⟨p,hp⟩ := Set.not_subset.mp (mt (fun h => Subset.antisymm
      ((filter_subset _ _).trans (filter_subset _ _)) h : P ⊆ regularPart P F →
        regularPart P F = P) hs : ¬ (P : Set Point) ⊆ (regularPart P F : Set Point))
    have hn' : ¬ F.smooth p := fun h => hp.2 (mem_filter.mpr ⟨by rw [hall]; exact hp.1,h⟩)
    exact unused_point hp.1 (by omega) (singular_unused hi hall hp.1 hn')
  exact near_reducible hi (by simp [hall]; omega)

end Orchard
