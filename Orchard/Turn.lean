module

public import Orchard.Wedge

/-! Sort the wires at each crossing by slope. Rotation passes from the largest
slope to the smallest slope on the opposite half of the pencil. -/
@[expose] public section
noncomputable section
namespace Orchard.Sweep
open Finset
open scoped Classical
variable {P : Finset Point} (W : Sweep P)

def Upper (l : Flat) (p : Point) := W.Extreme l false p
def Lower (l : Flat) (p : Point) := W.Extreme l true p
def Succ (l : Flat) (p q : Point) := q ∈ onLine P l ∧
  (W.Gap l true p q ∨ W.Upper l p ∧ W.Lower l q)
def succ (l : Flat) (p : Point) : Point :=
  if h : ∃ q, W.Succ l p q then h.choose else p
def rot (x : Flag) : Flag := ⟨x.l,W.succ x.l x.p,if W.Upper x.l x.p then !x.dir else x.dir⟩

variable {W} {p q r : Point} {l : Flat} {x y : Flag}
lemma upper_iff : W.Upper l p ↔ ∀ q ∈ onLine P l, W.X q ≤ W.X p := by
  simp [Upper,Extreme,k,sign]
lemma lower_iff : W.Lower l p ↔ ∀ q ∈ onLine P l, W.X p ≤ W.X q := Iff.rfl

lemma size (hl : l ∈ spanned P) : 2 ≤ (onLine P l).card := by
  obtain ⟨⟨p,q⟩,h,rfl⟩ := mem_image.mp hl
  obtain ⟨hp,hq,n⟩ := mem_offDiag.mp h
  exact one_lt_card.mpr ⟨p,mem_onLine.mpr ⟨hp,left_mem_affineSpan_pair _ _ _⟩,
    q,mem_onLine.mpr ⟨hq,right_mem_affineSpan_pair _ _ _⟩,n⟩

lemma extremes (W : Sweep P) (hl : l ∈ spanned P) (u : Bool) :
    ∃ p ∈ onLine P l, W.Extreme l u p :=
  exists_min_image _ (W.k u) (card_pos.mp (lt_of_lt_of_le (by decide) (size hl)))

lemma spec (W : Sweep P) (hl : l ∈ spanned P) (_hp : p ∈ onLine P l) :
    W.Succ l p (W.succ l p) := by
  have ex : ∃ q, W.Succ l p q := by
    by_cases h : W.Upper l p
    · obtain ⟨q,hq,hh⟩ := W.extremes hl true
      exact ⟨q,hq,.inr ⟨h,hh⟩⟩
    rw [upper_iff] at h
    push Not at h
    obtain ⟨q,hq,ht⟩ := h
    let A := (onLine P l).filter fun r => W.X p < W.X r
    obtain ⟨r,hr,he⟩ := exists_min_image A W.X ⟨q,mem_filter.mpr ⟨hq,ht⟩⟩
    obtain ⟨hr,he'⟩ := mem_filter.mp hr
    exact ⟨r,hr,.inl ⟨he',fun a ha lt => he a (mem_filter.mpr ⟨ha,lt⟩)⟩⟩
  rw [succ,dite_eq_left ex]
  exact ex.choose_spec

lemma Succ.outer (h : W.Succ l p q) (hp : p ∈ onLine P l) :
    W.Upper l p ↔ W.Lower l q := by
  rcases h.2 with h'|h'
  · exact iff_of_false (fun n => (show W.X p < W.X q from h'.1).not_ge
      (upper_iff.mp n q h.1)) (fun n => h'.1.not_ge (n _ hp))
  exact iff_of_true h'.1 h'.2

lemma Succ.gap (h : W.Succ l p q) (n : ¬ W.Upper l p) : W.Gap l true p q :=
  h.2.resolve_right fun e => n e.1

lemma Succ.inj (h : W.Succ l p r) (h' : W.Succ l q r) (hp : p ∈ onLine P l)
    (hq : q ∈ onLine P l) : p = q := by
  by_cases n : W.Upper l p
  · exact Extreme.uniq n ((h'.outer hq).mpr ((h.outer hp).mp n)) hp hq
  have n' : ¬ W.Upper l q := fun e => n ((h.outer hp).mpr ((h'.outer hq).mp e))
  have g := h.gap n
  have g' := h'.gap n'
  rcases lt_trichotomy (W.k true p) (W.k true q) with e|e|e
  · exact (g'.1.not_ge (g.2 _ hq e)).elim
  · exact W.k_inj _ (mem_onLine.mp hp).1 (mem_onLine.mp hq).1 e
  exact (g.1.not_ge (g'.2 _ hp e)).elim

lemma Succ.ne (h : W.Succ l p q) (hl : l ∈ spanned P) : p ≠ q := by
  rintro rfl
  rcases h.2 with e|⟨hu,hd⟩
  · exact e.1.false
  have hh : onLine P l ⊆ {p} := by
    intro r hr
    exact mem_singleton.mpr (W.inj (mem_onLine.mp hr).1 (mem_onLine.mp h.1).1
      (le_antisymm (upper_iff.mp hu _ hr) (hd _ hr)))
  have := (size hl).trans (card_le_card hh)
  simp at this

lemma Succ.skip (h : W.Succ l p q) (h' : W.Succ l q r)
    (hl : l ∈ rich P 3) : p ≠ r := by
  rintro rfl
  have ht := (mem_rich.mp hl).2
  suffices ∀ a b, W.Succ l a b → W.Succ l b a → W.Gap l true a b → False by
    rcases h.2 with g|g
    · exact this _ _ h h' g
    rcases h'.2 with g'|g'
    · exact this _ _ h' h g'
    exact h.ne (mem_rich.mp hl).1 (Extreme.uniq g.1 g'.1 h'.1 h.1)
  intro a b ha hb g
  have hba := hb.2.resolve_left fun g' => g.1.asymm g'.1
  have hs : onLine P l ⊆ {a,b} := by
    intro v hv
    have hn := (mem_onLine.mp hv).1
    rcases (hba.2 v hv).eq_or_lt with e|e
    · exact mem_insert.mpr (.inl (W.k_inj _ hn (mem_onLine.mp hb.1).1 e.symm))
    exact mem_insert.mpr (.inr (mem_singleton.mpr (W.inj hn (mem_onLine.mp ha.1).1
      (le_antisymm (upper_iff.mp hba.1 v hv) (g.2 _ hv e)))))
  have := (card_le_card hs).trans (card_insert_le _ _)
  rw [ht,card_singleton] at this
  omega

lemma rotAt (W : Sweep P) (h : Flag.At P x) : Flag.At P (W.rot x) :=
  ⟨h.1,(W.spec h.1 h.2).1⟩

lemma rotInj (hx : Flag.At P x) (hy : Flag.At P y) (e : W.rot x = W.rot y) : x = y := by
  rcases x with ⟨a,p,d⟩
  rcases y with ⟨b,q,f⟩
  simp only [rot,Flag.mk.injEq] at e
  obtain ⟨rfl,hs,hd⟩ := e
  have h := W.spec hx.1 hx.2
  change W.Succ a p (W.succ a p) at h
  rw [hs] at h
  have he : p = q := h.inj (W.spec hy.1 hy.2) hx.2 hy.2
  subst q
  have he : d = f := by split at hd <;> simpa using hd
  rw [he]

lemma rotRow (W : Sweep P) (h : Flag.At P x) (hl : x.l ∈ rich P 3) :
    Row P x.l x.p (W.rot x).p (W.rot (W.rot x)).p := by
  have s := W.spec h.1 h.2
  have t := W.spec h.1 s.1
  have a := s.ne h.1
  have b := t.ne h.1
  have c := s.skip t hl
  refine ⟨hl,(eq_of_subset_of_card_le (insert_subset h.2
    (insert_subset s.1 (singleton_subset_iff.mpr t.1))) ?_).symm⟩
  rw [(mem_rich.mp hl).2]
  simp [a,b,c]

lemma rot3 (W : Sweep P) (h : Flag.At P x) (hl : x.l ∈ rich P 3) :
    W.rot (W.rot (W.rot x)) = x.o := by
  rcases x with ⟨l,p,d⟩
  change l ∈ rich P 3 at hl
  let q := W.succ l p
  let r := W.succ l q
  have a : W.Succ l p q := W.spec h.1 h.2
  have b : W.Succ l q r := W.spec h.1 a.1
  have c : W.Succ l r (W.succ l r) := W.spec h.1 b.1
  have e : onLine P l = {p,q,r} := (W.rotRow h hl).2
  have eq : W.succ l r = p := by
    have he := c.1
    rw [e,mem_insert,mem_insert,mem_singleton] at he
    exact he.resolve_right (not_or.mpr ⟨Ne.symm (b.skip c hl),Ne.symm (c.ne h.1)⟩)
  obtain ⟨s,hs,hu⟩ := W.extremes (mem_rich.mp hl).1 false
  have n₁ : W.Upper l p → ¬ W.Upper l q :=
    fun hp hq => a.ne h.1 (Extreme.uniq hp hq h.2 a.1)
  have n₂ : W.Upper l q → ¬ W.Upper l r :=
    fun hq hr => b.ne h.1 (Extreme.uniq hq hr a.1 b.1)
  have n₃ : W.Upper l r → ¬ W.Upper l p :=
    fun hr hp => a.skip b hl (Extreme.uniq hp hr h.2 b.1)
  rw [e,mem_insert,mem_insert,mem_singleton] at hs
  change (⟨l,W.succ l r,if W.Upper l r then !(if W.Upper l q then
    !(if W.Upper l p then !d else d) else (if W.Upper l p then !d else d))
    else (if W.Upper l q then !(if W.Upper l p then !d else d) else
      (if W.Upper l p then !d else d))⟩ : Flag) = ⟨l,p,!d⟩
  rw [eq]
  change W.Upper l s at hu
  rcases hs with rfl|rfl|rfl
  · simp [hu,n₁ hu,mt n₃ (not_not.mpr hu)]
  · simp [hu,n₂ hu,mt n₁ (not_not.mpr hu)]
  · simp [hu,n₃ hu,mt n₂ (not_not.mpr hu)]

end Orchard.Sweep
