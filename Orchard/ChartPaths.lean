module

public import Orchard.SearchPath
public import Orchard.IncidenceTests

/-! The two search paths start in the same column order. They end in
opposite row orders, with the same order within each row. -/
@[expose] public section
noncomputable section
namespace Orchard.Gaps
open Finset
open scoped Classical
variable {P Q : Finset Point} {p q : Point} {l k : Flat} {X Y : Point → ℝ}

def PathFor (Q : Finset Point) (X Y : Point → ℝ) (goal : ℕ) : Prop :=
  ∃ L R : List Point, L.toFinset = Q ∧ L.Nodup ∧
    L.Pairwise (fun a b => X a < X b ∨ X a = X b ∧ Y a ≤ Y b) ∧
    score X L = 0 ∧ SearchPath Q X goal 0 (sector Q X Y) L R ∧
    R.toFinset = Q ∧ R.Nodup ∧
    R.Pairwise (fun a b => Y a ≤ Y b ∧ (Y a = Y b → X a < X b))

lemma chart_path (F : Frame Q X Y) (hx : Paired X Q)
    (h₄ : ∀ l ∈ sector Q X Y, (onLine Q l).card ≤ 4)
    {g : ℕ} (hg : ∀ R : List Point, R.toFinset = Q → R.Nodup →
      R.Pairwise (fun a b => Y a ≤ Y b ∧ (Y a = Y b → X a < X b)) → g ≤ score X R) :
    PathFor Q X Y g := by
  obtain ⟨L,R,hq,nd,hs,w,he,nd',hr⟩ := sector_trace F h₄
  have hp := paired_score (X := X) (k := 0) (show Paired X L.toFinset by rwa [hq]) nd
    (hs.imp (fun h => h.elim le_of_lt (fun h => h.1.le)))
    (hs.imp (fun _ e => ite_eq_right (not_lt.mpr e.ge)))
  exact ⟨L,R,hq,nd,hs,by omega,trace_iff_search.mpr ⟨w,hg R he nd' hr⟩,he,nd',hr⟩

lemma paired_path (F : Frame Q X Y) (hx : Paired X Q) (hy : Paired Y Q)
    (h₄ : ∀ l ∈ sector Q X Y, (onLine Q l).card ≤ 4) (hn : Q.card = 18) :
    PathFor Q X Y 9 := by
  apply chart_path F hx h₄
  intro R he nd hr
  have hy' : Paired Y R.toFinset := by rwa [he]
  have hp := paired_score (X := X) hy' nd (hr.imp fun h => h.1)
    (k := 1) (hr.imp (fun r e => ite_eq_left (r.2 e)))
  have hlen := List.toFinset_card_of_nodup nd
  rw [he] at hlen
  omega

lemma into_sector (hl : l ∈ rich P 2) (hp : p ∈ onLine P l) (hq : q ∈ onLine P l)
    (n : p ≠ q) (F : Frame (off P l) X Y)
    (hx : ∀ a ∈ off P l, ∀ b ∈ off P l, X a = X b ↔ area p a b = 0)
    (hy : ∀ a ∈ off P l, ∀ b ∈ off P l, Y a = Y b ↔ area q a b = 0)
    (hk : k ∈ spanned P) (np : p ∉ k) (nq : q ∉ k) :
    k ∈ sector (off P l) X Y ∪ sector (off P l) X (fun a => -Y a) := by
  have hw : onLine P l = {p,q} := by
    symm
    apply eq_of_subset_of_card_le (by simp [insert_subset_iff,hp,hq])
    rw [(mem_rich.mp hl).2,card_pair n]
  have sub (a : Point) (ha : a ∈ onLine P k) : a ∈ off P l := by
    apply off_mem.mpr
    obtain ⟨ha,hk⟩ := mem_onLine.mp ha
    refine ⟨ha,fun h => ?_⟩
    have h' := mem_onLine.mpr ⟨ha,h⟩
    rw [hw,mem_insert,mem_singleton] at h'
    rcases h' with rfl|rfl
    · exact np hk
    exact nq hk
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (Sweep.size hk)
  have ha' := sub a ha
  have hb' := sub b hb
  have e := join_eq hk (mem_onLine.mp ha).2 (mem_onLine.mp hb).2 ne
  have e' := join_eq hk (mem_onLine.mp hb).2 (mem_onLine.mp ha).2 ne.symm
  have hxy (x : Point) (h : x ∉ k) : area x a b ≠ 0 := by
    rw [← e,mem_iff_area ne] at h
    unfold area at *
    intro he
    exact h (by linarith)
  have nx := mt (hx _ ha' _ hb').mp (hxy p np)
  have ny := mt (hy _ ha' _ hb').mp (hxy q nq)
  rcases lt_or_gt_of_ne nx with h|h <;> rcases lt_or_gt_of_ne ny with g|g
  · rw [← e]
    exact mem_union_right _ (inversion F.neg ha' hb' h (neg_lt_neg g))
  · rw [← e]
    exact mem_union_left _ (inversion F ha' hb' h g)
  · rw [← e']
    exact mem_union_left _ (inversion F hb' ha' h g)
  rw [← e']
  exact mem_union_right _ (inversion F.neg hb' ha' h (neg_lt_neg g))

def Budgets (o t j : ℕ) (A B : Finset Flat) (P : Finset Point) : Prop :=
  let d := (A ∩ rich P 2).card
  let e := (B ∩ rich P 2).card
  let a := (A ∩ rich P 4).card
  let b := (B ∩ rich P 4).card
  (o = 10 ∧ t = 58 ∧ j = 1 ∧ ((d,e,a,b) = (4,5,1,0) ∨ (d,e,a,b) = (5,4,0,1))) ∨
  (a = 0 ∧ b = 0 ∧ j = 0 ∧
    ((o = 13 ∧ t = 59 ∧ d+e = 12 ∧ 5 ≤ d ∧ 5 ≤ e) ∨
     (o = 16 ∧ t = 58 ∧ d+e = 15 ∧ 5 ≤ d ∧ 5 ≤ e)))

/-- Every clean baseline of a hypothetical exception gives a matched
pair of normalized search paths with one of the six clean budgets. -/
theorem clean_paths (hn : P.card = 20) (ht : orchardNumber P.card < N P 3)
    (hc : l ∈ cleanEdges P) :
    let Q := off P l
    ∃ X Y, Frame Q X Y ∧ Paired X Q ∧ Paired Y Q ∧
      PathFor Q X Y 9 ∧ PathFor Q X (fun a => -Y a) 9 ∧
      Budgets (N P 2) (N P 3) (N P 4) (sector Q X Y) (sector Q X (fun a => -Y a)) P := by
  obtain ⟨hu,hv⟩ := twenty_refined hn ht
  obtain ⟨hl,hh⟩ := mem_filter.mp hc
  obtain ⟨p,hp,q,hq,n⟩ := one_lt_card.mp (Sweep.size (mem_rich.mp hl).1)
  have h₁ := hh p hp
  have h₂ := hh q hq
  let Q := off P l
  have he := join_eq (mem_rich.mp hl).1 (mem_onLine.mp hp).2 (mem_onLine.mp hq).2 n
  obtain ⟨X,Y,F,hx,hy⟩ := coord (Q := Q) n (fun _ h => by rw [he]; exact (off_mem.mp h).2)
  have px := pairs_of_pencil (mem_onLine.mp hp).1 (mem_rich.mp hl).1 (mem_onLine.mp hp).2 h₁ hx
  have py := pairs_of_pencil (mem_onLine.mp hq).1 (mem_rich.mp hl).1 (mem_onLine.mp hq).2 h₂ hy
  let A := sector Q X Y
  let B := sector Q X (fun a => -Y a)
  have hw (k) (hk : k ∈ A ∪ B) := section_full hl hp hq n F hx hy (mem_union.mp hk)
  have bound (k) (hk : k ∈ A ∪ B) : (onLine Q k).card ≤ 4 := by
    rw [show onLine Q k = onLine P k from (hw k hk).2]
    exact hu k (mem_erase.mp (hw k hk).1).2
  have hb : Paired (fun a => -Y a) Q := by
    intro a ha
    simpa only [neg_inj] using py a ha
  have hQ : Q.card = 18 := by
    have := off_size P l
    rw [(mem_rich.mp hl).2] at this
    unfold Q
    omega
  have ha k (hk : k ∈ A) := bound k (mem_union_left _ hk)
  have hb' k (hk : k ∈ B) := bound k (mem_union_right _ hk)
  refine ⟨X,Y,F,px,py,paired_path F px py ha hQ,paired_path F.neg px hb hb' hQ,?_⟩
  have hd : Disjoint A B := opposite F
  have sum (i : ℕ) (hi : i ≠ 3) : (A ∩ rich P i).card + (B ∩ rich P i).card =
      ((rich P i).erase l).card := by
    apply le_antisymm (sector_cap hd (fun k hk => (hw k hk).1) i)
    rw [← card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)]
    apply card_le_card
    intro k hk
    obtain ⟨ne,hk⟩ := mem_erase.mp hk
    obtain ⟨hs,hs'⟩ := mem_rich.mp hk
    have hkp : p ∉ k := fun h => hi (hs'.symm.trans (h₁ k hs h ne))
    have hkq : q ∉ k := fun h => hi (hs'.symm.trans (h₂ k hs h ne))
    rcases mem_union.mp (into_sector hl hp hq n F hx hy hs hkp hkq) with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨h,hk⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨h,hk⟩)
  have lower (S : Finset Flat) (hs : S ⊆ A ∪ B)
      (h : Q.card ≤ 2 * ∑ k ∈ S, cost (onLine Q k).card) :
      9 ≤ 2 * (S ∩ rich P 2).card + (S ∩ rich P 4).card := by
    have sum : ∑ k ∈ S, cost (onLine Q k).card =
        2 * (S ∩ rich P 2).card + (S ∩ rich P 4).card := by
      have hh (k) (hk : k ∈ S) : cost (onLine Q k).card =
          2 * (if k ∈ rich P 2 then (1:ℕ) else 0) + (if k ∈ rich P 4 then 1 else 0) := by
        obtain ⟨ha,hb⟩ := hw k (hs hk)
        have := (mem_erase.mp ha).2
        simp only [cost,show onLine Q k = onLine P k from hb,mem_rich,this,true_and]
        split_ifs <;> omega
      rw [sum_congr rfl hh,sum_add_distrib,← mul_sum,← card_filter,← card_filter,
        filter_mem_eq_inter,filter_mem_eq_inter]
    rw [sum] at h
    omega
  have hA := lower A subset_union_left (half F px py ha)
  have hB := lower B subset_union_right (half F.neg px hb hb')
  have h₂' := sum 2 (by decide)
  have h₄' := sum 4 (by decide)
  rw [card_erase_of_mem hl] at h₂'
  rw [erase_eq_of_notMem (show l ∉ rich P 4 from fun h => by
    have := (mem_rich.mp h).2
    have := (mem_rich.mp hl).2
    omega)] at h₄'
  change Budgets (N P 2) (N P 3) (N P 4) A B P
  simp only [Budgets,N,mem_insert,mem_singleton,Prod.mk.injEq] at hv ⊢
  rcases hv with h|h|h
  · refine Or.inr ⟨by omega,by omega,by omega,Or.inr ?_⟩
    omega
  · refine Or.inr ⟨by omega,by omega,by omega,Or.inl ?_⟩
    omega
  left
  omega

end Orchard.Gaps
