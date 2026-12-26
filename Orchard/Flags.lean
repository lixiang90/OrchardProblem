module

public import Orchard.Match

/-! Count directed flags, ends, and outer sectors. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical

def fanAt (P : Finset Point) (l : Flat) :=
  ((onLine P l) ×ˢ (univ : Finset Bool)).image fun u => Flag.mk l u.1 u.2
def fans (P : Finset Point) (A : Finset Flat) := A.biUnion (fanAt P)
def germs (P : Finset Point) := fans P (spanned P)
variable {P : Finset Point} {l : Flat} {x : Flag} {A : Finset Flat}

@[simp] lemma mem_fanAt : x ∈ fanAt P l ↔ x.l = l ∧ x.p ∈ onLine P l := by
  cases x
  simp [fanAt]
  grind
@[simp] lemma mem_fans : x ∈ fans P A ↔ x.l ∈ A ∧ x.p ∈ onLine P x.l := by
  simp [fans]
@[simp] lemma mem_germs : x ∈ germs P ↔ Flag.At P x := mem_fans
lemma card_fanAt (P : Finset Point) (l : Flat) :
    (fanAt P l).card = 2 * (onLine P l).card := by
  rw [fanAt,card_image_of_injective,card_product]
  · simp [mul_comm]
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  simpa using e
lemma card_fans (P : Finset Point) (A : Finset Flat) :
    (fans P A).card = ∑ l ∈ A, 2 * (onLine P l).card := by
  rw [fans,card_biUnion]
  · simp_rw [card_fanAt]
  intro l _ m _ n
  exact disjoint_left.mpr fun _ h h' => n ((mem_fanAt.mp h).1.symm.trans (mem_fanAt.mp h').1)

def exceptions (P : Finset Point) := spanned P \ rich P 3
lemma flag_lower (ho : N P 2 ≤ P.card) :
    6*(spanned P).card + (fans P (exceptions P)).card / 4 ≤
      (germs P).card + 3*P.card := by
  have hs : ∀ l ∈ spanned P,
      24 + (if l ∈ exceptions P then 2 * (onLine P l).card else 0) ≤
      4 * (2 * (onLine P l).card) + (if l ∈ rich P 2 then 12 else 0) := by
    intro l hl
    have h := Sweep.size hl
    simp only [exceptions,mem_sdiff,mem_rich,hl,true_and]
    split_ifs <;> omega
  have h := sum_le_sum hs
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,← sum_filter,
    ← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,
    inter_eq_right.mpr (show exceptions P ⊆ spanned P from sdiff_subset),
    inter_eq_right.mpr (show rich P 2 ⊆ spanned P from filter_subset _ _),
    sum_const,smul_eq_mul,← card_fans,← card_fans] at h
  unfold germs
  unfold N at ho
  omega

namespace Sweep
variable (W : Sweep P)

def ends := (germs P).filter fun x => (W.cross x).l = x.l
def outer := (germs P).filter fun x => W.Upper x.l x.p
def live := (germs P).filter W.Live

variable {W}

@[simp] lemma mem_ends : x ∈ W.ends ↔ Flag.At P x ∧ (W.cross x).l = x.l := by
  simp [ends]
@[simp] lemma mem_outer : x ∈ W.outer ↔ Flag.At P x ∧ W.Upper x.l x.p := by
  simp [outer]
@[simp] lemma mem_live : x ∈ W.live ↔ W.Live x :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_germs.mpr h.1,h⟩⟩

lemma card_ends (W : Sweep P) : W.ends.card ≤ 2 * P.card := by
  suffices W.ends.card ≤ (P ×ˢ (univ : Finset Bool)).card by simpa [mul_comm] using this
  apply card_le_card_of_injOn (fun x : Flag => (x.p,x.dir))
  · intro x hx
    exact mem_product.mpr ⟨(mem_onLine.mp (mem_ends.mp hx).1.2).1,mem_univ _⟩
  rintro ⟨a,p,d⟩ ha ⟨b,q,f⟩ hb e
  change (p,d) = (q,f) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨⟨ha,hp⟩,ea⟩ := mem_ends.mp ha
  obtain ⟨⟨hb,hq⟩,eb⟩ := mem_ends.mp hb
  have ht := no_step ha hp (cross_none.mp ea) hb (mem_onLine.mp hq).2
  have hu := no_step hb hq (cross_none.mp eb) ha (mem_onLine.mp hp).2
  have he : a = b := tie ha hb (mem_onLine.mp hp).2 (mem_onLine.mp hq).2 (le_antisymm hu ht)
  rw [he]

lemma card_outer (W : Sweep P) : W.outer.card ≤ 2 * (spanned P).card := by
  suffices W.outer.card ≤ (spanned P ×ˢ (univ : Finset Bool)).card by simpa [mul_comm] using this
  apply card_le_card_of_injOn (fun x : Flag => (x.l,x.dir))
  · intro x hx
    exact mem_product.mpr ⟨(mem_outer.mp hx).1.1,mem_univ _⟩
  rintro ⟨a,p,d⟩ ha ⟨b,q,f⟩ hb e
  change (a,d) = (b,f) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨ha,ea⟩ := mem_outer.mp ha
  obtain ⟨hb,eb⟩ := mem_outer.mp hb
  have he : p = q := Extreme.uniq ea eb ha.2 hb.2
  rw [he]

lemma of_lower (hx : Flag.At P x) (h : W.Lower (W.cross x).l (W.cross x).p) :
    ∃ f ∈ W.outer, W.T f = x := by
  have ha := W.crossAt hx
  obtain ⟨p,hp,he⟩ := W.extremes ha.1 false
  let f : Flag := ⟨(W.cross x).l,p,!(W.cross x).dir⟩
  have hf : Flag.At P f := ⟨ha.1,hp⟩
  have hh : W.Upper f.l f.p := he
  have hs := W.spec hf.1 hf.2
  have e : (W.rot f).p = (W.cross x).p :=
    Extreme.uniq ((hs.outer hf.2).mp hh) h hs.1 ha.2
  have hr : W.rot f = W.cross x := by
    unfold rot
    rw [ite_eq_left hh]
    change W.succ f.l f.p = (W.cross x).p at e
    rw [e]
    simp only [f,Bool.not_not]
  exact ⟨f,mem_outer.mpr ⟨hf,hh⟩,by rw [T,hr,cross_cross]⟩

lemma live_lower (W : Sweep P) :
    (germs P).card ≤ W.outer.card + W.live.card + 4*P.card := by
  let B := (germs P).filter fun x => W.rot x ∈ W.ends
  have hc : B.card ≤ W.ends.card := card_le_card_of_injOn W.rot
    (fun _ h => (mem_filter.mp h).2) (fun _ hx _ hy e => rotInj
      (mem_germs.mp (mem_filter.mp hx).1) (mem_germs.mp (mem_filter.mp hy).1) e)
  have hs : germs P ⊆ (W.outer ∪ W.live) ∪ (W.ends ∪ B) := by
    intro x hx
    have h := mem_germs.mp hx
    rw [mem_union,mem_union,mem_union,mem_outer,mem_live,mem_ends]
    by_cases ho : W.Upper x.l x.p
    · exact .inl (.inl ⟨h,ho⟩)
    by_cases he : (W.cross x).l = x.l
    · exact .inr (.inl ⟨h,he⟩)
    by_cases hr : (W.T x).l = x.l
    · exact .inr (.inr (mem_filter.mpr ⟨hx,mem_ends.mpr ⟨W.rotAt h,hr⟩⟩))
    exact .inl (.inr ⟨h,ho,he,hr⟩)
  have := (card_le_card hs).trans (card_union_le _ _)
  have := card_union_le W.outer W.live
  have := card_union_le W.ends B
  have := W.card_ends
  omega

end Sweep
end Orchard
