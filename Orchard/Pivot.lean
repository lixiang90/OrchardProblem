module

public import Orchard.Single
public import Orchard.Arcs
public import Orchard.Flanks

/-! Choose the cut at infinity and recover the stronger score bound
in the case of two singleton rows. -/
@[expose] public section
noncomputable section
namespace Orchard.Gaps
open Finset
open scoped Classical
variable {P Q : Finset Point} {q a b c : Point} {l m n : Flat} {X Y : Point → ℝ}

structure Leg (P : Finset Point) (q a : Point) (l : Flat) : Prop where
  line : l ∈ linesAt P 2 q
  pt : a ∈ onLine P l
  ne : a ≠ q
  pair : onLine P l = {q,a}

lemma leg_of_line (hq : q ∈ P) (hl : l ∈ linesAt P 2 q) : ∃ a, Leg P q a l := by
  have hq' := mem_onLine.mpr ⟨hq,(mem_filter.mp hl).2⟩
  have h₂ := (mem_rich.mp (mem_filter.mp hl).1).2
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < ((onLine P l).erase q).card by
    rw [card_erase_of_mem hq',h₂]; decide)
  obtain ⟨n,ha⟩ := mem_erase.mp ha
  refine ⟨a,hl,ha,n,?_⟩
  symm
  apply eq_of_subset_of_card_le (insert_subset hq' (singleton_subset_iff.mpr ha))
  rw [card_pair n.symm,h₂]

lemma Leg.distinct (ha : Leg P q a l) (hb : Leg P q b m) (hn : l ≠ m) : a ≠ b := by
  rintro rfl
  have e (k : Flat) (h : Leg P q a k) : joinPair (a,q) = k :=
    join_eq (mem_rich.mp (mem_filter.mp h.line).1).1
      (mem_onLine.mp h.pt).2 (mem_filter.mp h.line).2 h.ne
  exact hn ((e l ha).symm.trans (e m hb))

lemma choose_cut (hn : P.card = 20) (centre : Centre P q) :
    ∃ a b c l m n, Leg P q a l ∧ Leg P q b m ∧ Leg P q c n ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ linesAt P 2 q = {l,m,n} ∧ (arc P q a b c).card ≤ 5 := by
  obtain ⟨l,m,n,lm,ln,mn,e⟩ := card_eq_three.mp centre.2.1
  obtain ⟨a,ha⟩ := leg_of_line centre.1 (l := l) (by rw [e]; simp)
  obtain ⟨b,hb⟩ := leg_of_line centre.1 (l := m) (by rw [e]; simp)
  obtain ⟨c,hc⟩ := leg_of_line centre.1 (l := n) (by rw [e]; simp)
  have ab := ha.distinct hb lm
  have ac := ha.distinct hc ln
  have bc := hb.distinct hc mn
  rcases short_arc hn (mem_onLine.mp ha.pt).1 (mem_onLine.mp hb.pt).1
      (mem_onLine.mp hc.pt).1 ab ac bc q with h|h|h
  · exact ⟨_,_,_,_,_,_,ha,hb,hc,ab,ac,bc,e,h⟩
  · refine ⟨_,_,_,_,_,_,hb,hc,ha,bc,ab.symm,ac.symm,?_,h⟩
    rw [e]
    ext
    simp only [mem_insert,mem_singleton]
    tauto
  refine ⟨_,_,_,_,_,_,hc,ha,hb,ac.symm,bc.symm,ab,?_,h⟩
  rw [e]
  ext
  simp only [mem_insert,mem_singleton]
  tauto

lemma Leg.finite (ha : Leg P q a l) (hb : Leg P q b m) (ab : a ≠ b) :
    b ∈ off P l := by
  have h := (mem_onLine.mp hb.pt).1
  refine off_mem.mpr ⟨h,fun e => ?_⟩
  have hm := mem_onLine.mpr ⟨h,e⟩
  rw [ha.pair,mem_insert,mem_singleton] at hm
  exact hm.elim hb.ne ab.symm

lemma Leg.single (hb : Leg P q b m) {x : Point} (hx : x ∈ off P l)
    (hq : q ∈ l) (e : area q b x = 0) : x = b := by
  have hm := join_eq (mem_rich.mp (mem_filter.mp hb.line).1).1
    (mem_filter.mp hb.line).2 (mem_onLine.mp hb.pt).2 hb.ne.symm
  have he := (mem_iff_area hb.ne.symm).mpr e
  rw [hm] at he
  have h' := mem_onLine.mpr ⟨(off_mem.mp hx).1,he⟩
  rw [hb.pair,mem_insert,mem_singleton] at h'
  exact h'.resolve_left (fun e => (off_mem.mp hx).2 (e ▸ hq))

lemma PathFor.raise (h : PathFor Q X Y 0) (hn : Q.card = 18)
    {u v} (hs : Strip Q Y u v) : PathFor Q X Y 6 := by
  obtain ⟨L,R,hL,nL,sL,z,w,hR,nR,sR⟩ := h
  exact ⟨L,R,hL,nL,sL,z,trace_iff_search.mpr
    ⟨w.trace.1,hs.six hn hR nR sR⟩,hR,nR,sR⟩

lemma PathFor.lower (h : PathFor Q X Y 6)
    (hf : ∀ k ∈ sector Q X Y, onLine Q k = onLine P k ∧ (onLine P k).card ≤ 3) :
    3 ≤ (sector Q X Y ∩ rich P 2).card := by
  obtain ⟨L,R,_,_,_,z,w,_⟩ := h
  obtain ⟨w,hr⟩ := w.trace
  have hw := w.bound
  rw [z] at hw
  have e (k) (hk : k ∈ sector Q X Y) : cost (onLine Q k).card =
      2 * (if k ∈ rich P 2 then (1 : ℕ) else 0) := by
    have ⟨he,hu⟩ := hf k hk
    have hq := (mem_filter.mp hk).1
    have hs : k ∈ spanned P := by
      obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (Sweep.size hq)
      rw [he] at hx hy
      rw [← join_eq hq (mem_onLine.mp hx).2 (mem_onLine.mp hy).2 ne]
      exact join_mem (mem_onLine.mp hx).1 (mem_onLine.mp hy).1 ne
    simp only [he,cost,mem_rich,hs,true_and]
    split_ifs <;> omega
  rw [sum_congr rfl e,← mul_sum,← card_filter,filter_mem_eq_inter] at hw
  omega

/-- The four remaining budgets are 3+10, 4+9, 5+8 and 6+7, up to
interchanging the two signs of the row coordinate. -/
def ShortPaths (P : Finset Point) (q : Point) (l : Flat) : Prop :=
  let Q := off P l
  ∃ X Y b c, Frame Q X Y ∧ Paired X Q ∧ b ∈ Q ∧ c ∈ Q ∧ b ≠ c ∧
    Strip Q Y (Y b) (Y c) ∧
    (∀ x ∈ Q, (Q.filter fun y => Y y = Y x).card = if x = b ∨ x = c then 1 else 2) ∧
    PathFor Q X Y 6 ∧ PathFor Q X (fun a => -Y a) 6 ∧
    (∀ k ∈ sector Q X Y ∪ sector Q X (fun a => -Y a), q ∉ k ∧
      onLine Q k = onLine P k ∧ (onLine P k).card ≤ 3) ∧
    let i := (sector Q X Y ∩ rich P 2).card
    let j := (sector Q X (fun a => -Y a) ∩ rich P 2).card
    i+j = 13 ∧ 3 ≤ i ∧ 3 ≤ j

theorem short_paths (hn : P.card = 20) (ht : orchardNumber P.card < N P 3)
    (hc : cleanEdges P = ∅) :
    N P 2 = 16 ∧ ∃ q l, Centre P q ∧ l ∈ linesAt P 2 q ∧ ShortPaths P q l ∧
      ∀ E ⊆ rich P 2, (∀ k ∈ E, q ∉ k) →
        (repeated P E).card + (isolated P E).card ≤ 5 := by
  obtain ⟨ho,q,centre,chart,lim⟩ := without_clean hn ht hc
  obtain ⟨a,b,c,l,m,n,ha,hb,hc',ab,ac,bc,all,small⟩ := choose_cut hn centre
  refine ⟨ho,q,l,centre,ha.line,?_,lim⟩
  obtain ⟨X,Y,F,hX,hY,scale,path,rev,count,full⟩ := chart l ha.line
  obtain ⟨k,hk,scale⟩ := scale a ha.pt ha.ne
  let Q := off P l
  have ⟨hl,hql⟩ := mem_filter.mp ha.line
  have hs := (mem_rich.mp hl).1
  have hQ : Q.card = 18 := by
    have := off_size P l
    rw [(mem_rich.mp hl).2] at this
    unfold Q
    omega
  have hB : b ∈ Q := ha.finite hb ab
  have hC : c ∈ Q := ha.finite hc' ac
  have nzero (x) (hx : x ∈ Q) : area a q x ≠ 0 := by
    intro h
    have he := (mem_iff_area ha.ne).mpr h
    rw [join_eq hs (mem_onLine.mp ha.pt).2 hql ha.ne] at he
    exact (off_mem.mp hx).2 he
  have sb (x) (hx : x ∈ Q) (he : Y x = Y b) : x = b :=
    hb.single hx hql ((hY _ hB _ hx).mp he.symm)
  have sc (x) (hx : x ∈ Q) (he : Y x = Y c) : x = c :=
    hc'.single hx hql ((hY _ hC _ hx).mp he.symm)
  have pairs (x) (hx : x ∈ Q) :
      (Q.filter fun y => Y y = Y x).card = if x = b ∨ x = c then 1 else 2 := by
    split
    · rename_i h
      have e : (Q.filter fun y => Y y = Y x) = {x} := by
        ext y
        rw [mem_filter,mem_singleton]
        refine ⟨fun ⟨hy,e⟩ => ?_,by rintro rfl; exact ⟨hx,rfl⟩⟩
        rcases h with rfl|rfl
        · exact sb _ hy e
        exact sc _ hy e
      rw [e,card_singleton]
    rename_i h
    obtain ⟨r,hr,hqr,ne,hxr,e⟩ := pencil_fibre centre.1 hs hql hY hx
    have ht' : (onLine P r).card = 3 := by
      have := three_limit hn ht ho _ hr
      have := Sweep.size hr
      by_contra hh
      have hm : r ∈ linesAt P 2 q := mem_filter.mpr ⟨mem_rich.mpr ⟨hr,by omega⟩,hqr⟩
      rw [all,mem_insert,mem_insert,mem_singleton] at hm
      have hx' := mem_onLine.mpr ⟨(off_mem.mp hx).1,hxr⟩
      have nq : x ≠ q := fun e => (off_mem.mp hx).2 (e ▸ hql)
      rcases hm with eq|eq|eq
      · exact ne eq
      · rw [eq,hb.pair,mem_insert,mem_singleton] at hx'
        exact h (.inl (hx'.resolve_left nq))
      rw [eq,hc'.pair,mem_insert,mem_singleton] at hx'
      exact h (.inr (hx'.resolve_left nq))
    unfold Q
    rw [e,card_erase_of_mem (mem_onLine.mpr ⟨centre.1,hqr⟩),ht']
  have strip : Strip Q Y (Y b) (Y c) := by
    constructor
    · have sub : (Q.filter fun x => (Y x-Y b)*(Y x-Y c) ≤ 0) ⊆ arc P q a b c ∪ {b,c} := by
        intro x hx
        obtain ⟨hx,h⟩ := mem_filter.mp hx
        rcases h.eq_or_lt with e|lt
        · apply mem_union_right
          rw [mem_insert,mem_singleton]
          exact (mul_eq_zero.mp e).imp (fun h => sb x hx (sub_eq_zero.mp h))
            (fun h => sc x hx (sub_eq_zero.mp h))
        exact mem_union_left _ (mem_filter.mpr ⟨(off_mem.mp hx).1,
          chart_arc hk (nzero x hx) (nzero b hB) (nzero c hC)
            (scale x hx b hB) (scale x hx c hC) lt⟩)
      have := (card_le_card sub).trans (card_union_le _ _)
      rw [card_pair bc] at this
      omega
    intro x hx h
    rw [pairs x hx,ite_eq_right]
    rintro (rfl|rfl) <;> simp at h
  have h₁ := path.raise hQ strip
  have h₂ := rev.raise hQ strip.neg
  exact ⟨X,Y,b,c,F,hX,hB,hC,bc,strip,pairs,h₁,h₂,full,count,
    h₁.lower (fun r h => (full r (mem_union_left _ h)).2),
    h₂.lower (fun r h => (full r (mem_union_right _ h)).2)⟩

end Orchard.Gaps
