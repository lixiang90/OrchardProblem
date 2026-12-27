import Orchard.Pivot

/-! Executable search over words of interval reversals, without the C++
bit masks, graph pruning or endpoint hash table. This file can be checked
independently with lake env lean -DwarningAsError=true Search/Words.lean. -/
namespace Orchard.Gaps.Words
open Finset

abbrev Move := ℕ × ℕ

def start : ℕ → List ℕ
  | 0 => []
  | n+1 => 0 :: 0 :: (start n).map Nat.succ

def points : List ℕ → ℕ
  | a :: b :: t => (if a < b then 1 else 0) + points t
  | _ => 0

def turn {α : Type} (L : List α) (m : Move) : List α :=
  let rest := L.drop m.1
  L.take m.1 ++ (rest.take m.2).reverse ++ rest.drop m.2

def legal (L : List ℕ) (prev d j : ℕ) (m : Move) : Bool :=
  decide (prev < m.1+m.2 ∧ m.1+m.2 ≤ L.length ∧
    ((m.2 = 2 ∧ 0 < d) ∨ m.2 = 3 ∨ (m.2 = 4 ∧ 0 < j)) ∧
    ((L.drop m.1).take m.2).Pairwise (· < ·))

def moves (L : List ℕ) (prev d j : ℕ) : List Move :=
  ((List.range L.length).flatMap fun i => [(i,2),(i,3),(i,4)]).filter (legal L prev d j)

def debit (m : Move) (k : ℕ) := if m.2 = k then 1 else 0

def stops (L : List ℕ) (goal d j : ℕ) : List (List Move × List ℕ) :=
  if goal ≤ points L ∧ d = 0 ∧ j = 0 then [([],L)] else []

/-- Return the word and the final column order. Stop and continue are
both allowed when the two budgets vanish. -/
def enumerate (goal : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → List (List Move × List ℕ)
  | 0, _, d, j, L => stops L goal d j
  | fuel+1, prev, d, j, L =>
    if goal ≤ points L + 2*d + j then
      stops L goal d j ++ (moves L prev d j).flatMap fun m =>
        (enumerate goal fuel m.1 (d-debit m 2) (j-debit m 4) (turn L m)).map
          fun r => (m::r.1,r.2)
    else []

def words (goal d j : ℕ) := enumerate goal 306 0 d j (start 9)

example : start 9 = [0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8] := by decide +kernel
example : enumerate 1 1 0 0 0 [0,1,2] = [([],[0,1,2])] := by decide +kernel
example : enumerate 0 1 0 1 0 [0,1] = [([(0,2)],[1,0])] := by decide +kernel

noncomputable section
open scoped Classical
variable {Q : Finset Point} {X Y : Point → ℝ} {f : Point → ℕ}
  {A B C L R : List Point} {T : Finset Flat} {goal prev fuel : ℕ}

def Coding (X : Point → ℝ) (f : Point → ℕ) (Q : Finset Point) :=
  ∀ a ∈ Q, ∀ b ∈ Q, X a < X b ↔ f a < f b

lemma coding (h : Paired X L.toFinset) (nd : L.Nodup)
    (hs : L.Pairwise fun a b => X a ≤ X b) :
    ∃ f, Coding X f L.toFinset ∧ L.map f = start (L.length/2) := by
  induction L using List.twoStepInduction with
  | nil => exact ⟨fun _ => 0,by simp [Coding],rfl⟩
  | singleton a =>
    have hv := h a (by simp)
    have := card_filter_le (s := [a].toFinset) (fun y => X y = X a)
    simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,card_singleton] at this hv
    omega
  | cons_cons a b t ih =>
    simp only [List.pairwise_cons,List.forall_mem_cons] at hs
    have hc := h a (by simp)
    have hab : X a = X b := by
      by_contra ne
      have hl := lt_of_le_of_ne hs.1.1 ne
      have ho : ((a :: b :: t).toFinset.filter fun c => X c = X a) ⊆ {a} := by
        intro c h'
        obtain ⟨hm,heq⟩ := mem_filter.mp h'
        simp only [List.mem_toFinset,List.mem_cons] at hm
        rcases hm with rfl|rfl|hm
        · exact mem_singleton_self _
        · exact (ne heq.symm).elim
        exact (hl.not_ge ((hs.2.1 c hm).trans heq.le)).elim
      have := card_le_card ho
      rw [card_singleton,hc] at this
      omega
    have hn := List.nodup_cons.mp nd
    have n : a ≠ b := by rintro rfl; exact hn.1 (by simp)
    have hf : ((a :: b :: t).toFinset.filter fun c => X c = X a) = {a,b} := by
      symm
      apply eq_of_subset_of_card_le
      · simp [insert_subset_iff,hab]
      rw [hc,card_pair n]
    have gt (c) (hm : c ∈ t) : X a < X c := by
      refine lt_of_le_of_ne (hs.1.2 c hm) ?_
      intro e
      have hl : c ∈ (a :: b :: t).toFinset.filter fun y => X y = X a :=
        mem_filter.mpr ⟨by simp [hm],e.symm⟩
      rw [hf,mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl
      · exact hn.1 (by simp [hm])
      exact (List.nodup_cons.mp hn.2).1 hm
    have h' : Paired X t.toFinset := by
      intro c hm
      have hw := h c (by simp [List.mem_toFinset.mp hm])
      simpa [filter_insert,(gt c (List.mem_toFinset.mp hm)).ne,← hab] using hw
    obtain ⟨g,hg,ht⟩ := ih h' (List.nodup_cons.mp hn.2).2 hs.2.2
    let f (x : Point) := if X x = X a then 0 else Nat.succ (g x)
    have eq (x) (hx : x ∈ t) : f x = Nat.succ (g x) := ite_eq_right (gt x hx).ne'
    refine ⟨f,?_,?_⟩
    · intro x hx y hy
      simp only [List.mem_toFinset,List.mem_cons] at hx hy
      rcases hx with rfl|rfl|hx <;> rcases hy with rfl|rfl|hy
      all_goals first
        | (rw [eq _ hx,eq _ hy,Nat.succ_lt_succ_iff]; exact hg _ (List.mem_toFinset.mpr hx) _
            (List.mem_toFinset.mpr hy))
        | (have h := gt x hx; rw [eq x hx]; simp [f,← hab,h.not_gt])
        | (have h := gt y hy; rw [eq y hy]; simp [f,← hab,h])
        | simp [f,← hab]
    have he : t.map f = (t.map g).map Nat.succ := by
      rw [List.map_map]
      exact List.map_congr_left eq
    simp only [List.map_cons,List.length_cons,he,ht]
    rw [show (t.length+1+1)/2 = t.length/2+1 by omega,start]
    simp [f,← hab]

lemma score_code (cf : Coding X f Q) (hs : L.toFinset ⊆ Q) :
    points (L.map f) = score X L := by
  induction L using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b t ih =>
    have ht : t.toFinset ⊆ Q := fun x hx => hs (by simp [List.mem_toFinset.mp hx])
    simp only [List.map_cons,points,score,rise,ih ht,cf a (hs (by simp)) b (hs (by simp))]

def quota (Q : Finset Point) (T : Finset Flat) (i : ℕ) :=
  ∑ l ∈ T, if (onLine Q l).card = i then 1 else 0

lemma budget_eq :
    ∑ l ∈ T, cost (onLine Q l).card = 2 * quota Q T 2 + quota Q T 4 := by
  unfold quota
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  unfold cost
  split_ifs <;> omega

lemma flip_block {α : Type} (A B C : List α) :
    turn (A ++ B ++ C) (A.length,B.length) = A ++ B.reverse ++ C := by
  simp [turn,List.append_assoc]

lemma admissible (hi : B.Pairwise (fun a b => X a < X b)) (cf : Coding X f Q)
    (hs : B.toFinset ⊆ Q) : (B.map f).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact hi.imp_of_mem (fun hx hy he => (cf _ (hs (List.mem_toFinset.mpr hx))
    _ (hs (List.mem_toFinset.mpr hy))).mp he)

/-- A word replays on the original labelled list, reversing all the
incident points on each line exactly once. -/
inductive Replays (Q : Finset Point) :
    Finset Flat → List Point → List Point → List Move → Prop where
  | done (R : List Point) : Replays Q ∅ R R []
  | step {T : Finset Flat} {l : Flat} {A B C R : List Point} {w : List Move}
      (hl : l ∈ T) (he : B.toFinset = onLine Q l)
      (tail : Replays Q (T.erase l) (A ++ B.reverse ++ C) R w) :
      Replays Q T (A ++ B ++ C) R ((A.length,B.length)::w)

lemma accepted (cf : Coding X f Q) (hs : B.toFinset ⊆ Q) (A C : List Point)
    (hi : B.Pairwise (fun a b => X a < X b)) (pos : prev < A.length+B.length)
    (h₂ : 2 ≤ B.length) (h₄ : B.length ≤ 4)
    {d j : ℕ} (hd : B.length = 2 → 0 < d) (hj : B.length = 4 → 0 < j) :
    (A.length,B.length) ∈ moves ((A ++ B ++ C).map f) prev d j := by
  rw [moves,List.mem_filter]
  constructor
  · apply List.mem_flatMap.mpr
    refine ⟨A.length,List.mem_range.mpr ?_,?_⟩
    · simp only [List.length_map,List.length_append]
      omega
    rcases (show B.length = 2 ∨ B.length = 3 ∨ B.length = 4 by omega) with h|h|h <;> simp [h]
  rw [legal,decide_eq_true_eq]
  simp only [List.length_map,List.length_append]
  refine ⟨pos,by omega,by omega,?_⟩
  rw [List.map_append,List.map_append,List.append_assoc]
  have e : (List.drop A.length (A.map f ++ (B.map f ++ C.map f))).take B.length = B.map f := by
    rw [← List.length_map (f := f) (as := A),List.drop_left,
        ← List.length_map (f := f) (as := B),List.take_left]
  rw [e]
  exact admissible hi cf hs

theorem enumerated (w : SearchPath Q X goal prev T L R) (cf : Coding X f Q)
    (hs : L.toFinset ⊆ Q) (bound : T.card ≤ fuel) :
    ∃ word, (word,R.map f) ∈ enumerate goal fuel prev (quota Q T 2) (quota Q T 4) (L.map f)
      ∧ Replays Q T L R word := by
  induction w generalizing fuel with
  | @done R prev h =>
    have hv := h.trans_eq (score_code cf hs).symm
    refine ⟨[],?_,.done _⟩
    cases fuel <;> simp [enumerate,stops,quota,hv]
  | @step prev T l A B C R hl he hlen h₂ h₄ hi pos budget tail ih =>
    have ht := card_pos.mpr (show T.Nonempty from ⟨l,hl⟩)
    cases fuel with
    | zero => omega
    | succ fuel =>
      have htail : (A ++ B.reverse ++ C).toFinset ⊆ Q := by
        simpa only [List.toFinset_append,List.toFinset_reverse] using hs
      obtain ⟨word,hw,wr⟩ := ih htail (show (T.erase l).card ≤ fuel by
        rw [card_erase_of_mem hl]; omega)
      let m : Move := (A.length,B.length)
      have eq (i : ℕ) : quota Q T i = debit m i + quota Q (T.erase l) i := by
        unfold quota
        rw [← add_sum_erase _ _ hl]
        simp [debit,m,hlen]
      have hB : B.toFinset ⊆ Q := he.symm ▸ (show onLine Q l ⊆ Q from filter_subset _ _)
      have hm : m ∈ moves ((A ++ B ++ C).map f) prev (quota Q T 2) (quota Q T 4) := by
        apply accepted cf hB _ _ hi pos h₂ h₄
        · intro h; rw [eq]; simp [debit,m,h]
        intro h; rw [eq]; simp [debit,m,h]
      refine ⟨m::word,?_,.step hl he wr⟩
      have hb : goal ≤ points ((A ++ B ++ C).map f) + 2*quota Q T 2 + quota Q T 4 := by
        rw [score_code cf hs,add_assoc,← budget_eq]
        exact budget
      rw [enumerate,ite_eq_left hb]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨m,hm,
        List.mem_map.mpr ⟨(word,R.map f),?_,rfl⟩⟩)
      have flip : turn ((A ++ B ++ C).map f) m = (A ++ B.reverse ++ C).map f := by
        simpa only [m,List.length_map,List.map_append,List.map_reverse] using
          flip_block (A.map f) (B.map f) (C.map f)
      rw [flip,eq 2,eq 4,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
      exact hw

/-- A geometric path of length at most the number of spanned lines has
an executable representative. The input here is the same fixed 18-digit
word for both charts and for every point set. -/
theorem path_covered (hn : Q.card = 18) (hx : Paired X Q)
    (h : PathFor Q X Y goal) :
    let T := sector Q X Y
    ∃ L R f word, L.toFinset = Q ∧ L.Nodup ∧ Coding X f Q ∧ L.map f = start 9 ∧
      L.Pairwise (fun a b => X a < X b ∨ X a = X b ∧ Y a ≤ Y b) ∧
      R.toFinset = Q ∧ R.Nodup ∧
      R.Pairwise (fun a b => Y a ≤ Y b ∧ (Y a = Y b → X a < X b)) ∧
      (word,R.map f) ∈ words goal (quota Q T 2) (quota Q T 4) ∧
      Replays Q T L R word := by
  obtain ⟨L,R,hL,nL,sL,_,w,hR,nR,sR⟩ := h
  obtain ⟨f,cf,init⟩ := coding (show Paired X L.toFinset by rwa [hL]) nL
    (sL.imp fun g => g.elim le_of_lt (fun a => a.1.le))
  have hl := List.toFinset_card_of_nodup nL
  rw [hL,hn] at hl
  rw [hL] at cf
  rw [← hl] at init
  have cap : (sector Q X Y).card ≤ 306 := by
    apply (card_filter_le _ _).trans
    unfold spanned
    apply card_image_le.trans
    rw [offDiag_card,hn]
  obtain ⟨word,mem,run⟩ := enumerated w cf hL.subset cap
  rw [init] at mem
  exact ⟨L,R,f,word,hL,nL,cf,init,sL,hR,nR,sR,mem,run⟩

#print axioms enumerated
#print axioms path_covered

/-- The second endpoint is read backwards. Two-point rows must therefore
have opposite within-row order. The budget counts singleton rows exactly. -/
def aligns : ℕ → List ℕ → List ℕ → Bool
  | s, [], [] => s == 0
  | s, a::l, z::r =>
    (0 < s && a == z && aligns (s-1) l r) ||
      match l,r with
      | b::u,y::v => a < b && a == y && b == z && aligns s u v
      | _,_ => false
  | _,_,_ => false
termination_by _ L _ => L.length

lemma singleton_ok {s : ℕ} {l r : List ℕ} (a : ℕ) (h : aligns s l r) :
    aligns (1+s) (a::l) (a::r) := by
  cases l <;> cases r <;> rw [aligns] <;> simp [Nat.add_comm,h]

def pairedWords (s d j e k goal : ℕ) :=
  (words goal d j).flatMap fun a =>
    ((words goal e k).filter fun b => aligns s a.2 b.2.reverse).map fun b => (a.1,b.1)

lemma same_set {α : Type} [DecidableEq α] {l r : List α}
    (nl : l.Nodup) (nr : r.Nodup) (he : l.toFinset = r.toFinset) : l.Perm r := by
  apply (List.perm_ext_iff_of_nodup nl nr).mpr
  intro x
  rw [← List.mem_toFinset,he,List.mem_toFinset]

lemma cut {z : ℝ} (he : L.toFinset = Q) (hs : L.Pairwise fun a b => Y a ≤ Y b)
    (hz : ∀ x ∈ Q, z ≤ Y x) :
    ∃ A B, L = A ++ B ∧ A.toFinset = Q.filter (fun x => Y x = z) ∧
      B.toFinset = Q.filter (fun x => z < Y x) := by
  obtain ⟨U,V,W,rfl,hu,hv,hw⟩ := split_level z hs
  have e : U = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    exact (hu x hx).not_ge (hz x (by rw [← he]; simp [hx]))
  subst U
  simp only [List.nil_append] at he ⊢
  refine ⟨V,W,rfl,?_,?_⟩
  · ext x
    rw [mem_filter,← he,List.mem_toFinset,List.mem_toFinset,List.mem_append]
    exact ⟨fun hx => ⟨Or.inl hx,hv x hx⟩,fun ⟨h,e⟩ =>
      h.resolve_right fun hx => (hw x hx).ne e.symm⟩
  ext x
  rw [mem_filter,← he,List.mem_toFinset,List.mem_toFinset,List.mem_append]
  exact ⟨fun hx => ⟨Or.inr hx,hw x hx⟩,fun ⟨h,e⟩ =>
    h.resolve_left fun hx => e.ne (hv x hx).symm⟩

theorem align_aux {J : Finset Point} (cf : Coding X f Q)
    (rows : ∀ x ∈ Q, (Q.filter fun y => Y y = Y x).card = if x ∈ J then 1 else 2)
    (hl : L.toFinset = Q) (hr : R.toFinset = Q)
    (nl : L.Nodup) (nr : R.Nodup)
    (sl : L.Pairwise fun a b => Y a ≤ Y b ∧ (Y a = Y b → X a < X b))
    (sr : R.Pairwise fun a b => Y a ≤ Y b ∧ (Y a = Y b → X b < X a)) :
    aligns (Q ∩ J).card (L.map f) (R.map f) := by
  induction Q using Finset.strongInductionOn generalizing L R with
  | _ Q ih =>
  by_cases ne : Q.Nonempty
  · obtain ⟨x,hx,hmin⟩ := exists_min_image Q Y ne
    let S := Q.filter fun y => Y y = Y x
    let T := Q.filter fun y => Y x < Y y
    obtain ⟨A,B,rfl,hA,hB⟩ := cut hl (sl.imp fun h => h.1) hmin
    obtain ⟨C,D,rfl,hC,hD⟩ := cut hr (sr.imp fun h => h.1) hmin
    obtain ⟨na,nb,_⟩ := List.nodup_append.mp nl
    obtain ⟨nc,nd,_⟩ := List.nodup_append.mp nr
    obtain ⟨sa,sb,_⟩ := List.pairwise_append.mp sl
    obtain ⟨sc,sd,_⟩ := List.pairwise_append.mp sr
    have ea {a} (ha : a ∈ A) : a ∈ S := by rw [show S = A.toFinset from hA.symm]; exact List.mem_toFinset.mpr ha
    have ec {a} (ha : a ∈ C) : a ∈ S := by rw [show S = C.toFinset from hC.symm]; exact List.mem_toFinset.mpr ha
    have inc : A.Pairwise (fun a b => X a < X b) :=
      sa.imp_of_mem fun ha hb h => h.2 ((mem_filter.mp (ea ha)).2.trans (mem_filter.mp (ea hb)).2.symm)
    have eq : A = C.reverse := by
      refine List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => (h.asymm h').elim) inc ?_
        (same_set na (List.nodup_reverse.mpr nc) (by rw [List.toFinset_reverse,hA,hC]))
      rw [List.pairwise_reverse]
      exact sc.imp_of_mem fun ha hb h =>
        h.2 ((mem_filter.mp (ec ha)).2.trans (mem_filter.mp (ec hb)).2.symm)
    have st : T ⊂ Q := by
      refine ⟨filter_subset _ _,fun h => ?_⟩
      exact (lt_irrefl _) (mem_filter.mp (h hx)).2
    have cf' : Coding X f T := fun a ha b hb => cf _ (st.1 ha) _ (st.1 hb)
    have r' (y) (hy : y ∈ T) : (T.filter fun z => Y z = Y y).card =
        if y ∈ J then 1 else 2 := by
      rw [← rows y (st.1 hy)]
      congr 1
      ext z
      simp only [T,mem_filter]
      have := (mem_filter.mp hy).2
      grind
    have tail := ih T st cf' r' hB hD nb nd sb sd
    have len : A.length = if x ∈ J then 1 else 2 := by
      rw [← List.toFinset_card_of_nodup na,hA,rows _ hx]
    have jt (y) (hy : y ∈ S) : y ∈ J ↔ x ∈ J := by
      obtain ⟨hy,e⟩ := mem_filter.mp hy
      have h := rows y hy
      rw [e,rows x hx] at h
      split_ifs at h <;> first | contradiction | tauto
    have nsum : (Q ∩ J).card = (S ∩ J).card + (T ∩ J).card := by
      have e : Q = S ∪ T := by
        ext y
        simp only [S,T,mem_union,mem_filter]
        by_cases h : y ∈ Q
        · have := hmin y h
          grind
        simp [h]
      have hd : Disjoint S T := by
        apply disjoint_left.mpr
        intro y ha hb
        exact (mem_filter.mp hb).2.ne (mem_filter.mp ha).2.symm
      calc
        _ = ((S ∪ T) ∩ J).card := by rw [← e]
        _ = _ := by rw [union_inter_distrib_right,card_union_of_disjoint
          (hd.mono inter_subset_left inter_subset_left)]
    have cev : C = A.reverse := by rw [eq,List.reverse_reverse]
    rw [cev,nsum]
    by_cases h : x ∈ J
    · have hS : S ∩ J = S := inter_eq_left.mpr fun y hy => (jt y hy).mpr h
      rw [hS,show S.card = 1 by exact (rows x hx).trans (ite_eq_left h)]
      rw [ite_eq_left h] at len
      obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp len
      change aligns (1 + (T ∩ J).card) (f a :: B.map f) (f a :: D.map f)
      exact singleton_ok _ tail
    have hS : S ∩ J = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
      h ((jt y (mem_inter.mp hy).1).mp (mem_inter.mp hy).2)
    rw [hS,card_empty,zero_add]
    rw [ite_eq_right h] at len
    obtain ⟨a,b,rfl⟩ : ∃ a b, A = [a,b] := by
      cases A with
      | nil => simp at len
      | cons a t =>
        obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show t.length = 1 by
          rw [List.length_cons] at len; omega)
        exact ⟨_,_,rfl⟩
    have lt : f a < f b := (cf a (mem_filter.mp (ea (by simp))).1
      b (mem_filter.mp (ea (by simp))).1).mp ((List.pairwise_cons.mp inc).1 _ (by simp))
    change aligns (T ∩ J).card (f a :: f b :: B.map f) (f b :: f a :: D.map f)
    rw [aligns]
    simp [lt,tail]
  have he := not_nonempty_iff_eq_empty.mp ne
  simp only [he,List.toFinset_eq_empty_iff] at hl hr
  subst L R
  simp [aligns,he]

theorem pair_covered (hn : Q.card = 18) (hx : Paired X Q)
    {J : Finset Point} (rows : ∀ x ∈ Q,
      (Q.filter fun y => Y y = Y x).card = if x ∈ J then 1 else 2)
    (h : PathFor Q X Y goal) (g : PathFor Q X (fun a => -Y a) goal) :
    let T := sector Q X Y
    let U := sector Q X (fun a => -Y a)
    ∃ a b L R M S, (a,b) ∈ pairedWords (Q ∩ J).card
      (quota Q T 2) (quota Q T 4) (quota Q U 2) (quota Q U 4) goal ∧
      Replays Q T L R a ∧ Replays Q U M S b ∧
      L.toFinset = Q ∧ M.toFinset = Q ∧
      L.Pairwise (fun x y => X x < X y ∨ X x = X y ∧ Y x ≤ Y y) ∧
      M.Pairwise (fun x y => X x < X y ∨ X x = X y ∧ -Y x ≤ -Y y) := by
  obtain ⟨L,R,f,a,hL,nL,cf,init,sL,hR,nR,sR,mem,run⟩ := path_covered hn hx h
  obtain ⟨M,S,hM,nM,sM,_,w,hS,nS,sS⟩ := g
  have asc (A : List Point) (he : A.toFinset = Q)
      (hs : A.Pairwise fun x y => X x ≤ X y) : (A.map f).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    apply hs.imp_of_mem
    intro x y hx hy le
    apply le_of_not_gt
    rw [← cf _ (he ▸ List.mem_toFinset.mpr hy) _ (he ▸ List.mem_toFinset.mpr hx)]
    exact le.not_gt
  have eq := List.Perm.eq_of_pairwise (fun _ _ _ _ a b => le_antisymm a b)
    (asc M hM (sM.imp fun r => r.elim le_of_lt fun h => h.1.le))
    (asc L hL (sL.imp fun r => r.elim le_of_lt fun h => h.1.le))
    ((same_set nM nL (hM.trans hL.symm)).map f)
  have cap : (sector Q X (fun a => -Y a)).card ≤ 306 := by
    apply (card_filter_le _ _).trans
    unfold spanned
    apply card_image_le.trans
    rw [offDiag_card,hn]
  obtain ⟨b,hb,run'⟩ := enumerated w cf hM.subset cap
  rw [eq,init] at hb
  have sr : S.reverse.Pairwise (fun a b => Y a ≤ Y b ∧ (Y a = Y b → X b < X a)) := by
    rw [List.pairwise_reverse]
    exact sS.imp fun r => ⟨neg_le_neg_iff.mp r.1,fun e => r.2 (congrArg Neg.neg e.symm)⟩
  have hit := align_aux cf rows hR (by rw [List.toFinset_reverse,hS]) nR
    (List.nodup_reverse.mpr nS) sR sr
  rw [List.map_reverse] at hit
  exact ⟨a,b,L,R,M,S,List.mem_flatMap.mpr ⟨_,mem,List.mem_map.mpr
    ⟨(b,S.map f),List.mem_filter.mpr ⟨hb,hit⟩,rfl⟩⟩,run,run',hL,hM,sL,sM⟩

#print axioms align_aux
#print axioms pair_covered

variable {P : Finset Point} {l : Flat}

def Allowed (singles d j e k goal : ℕ) : Prop :=
  (singles = 0 ∧ goal = 9 ∧
    ((d = 4 ∧ j = 1 ∧ e = 5 ∧ k = 0) ∨ (d = 5 ∧ j = 0 ∧ e = 4 ∧ k = 1) ∨
     (j = 0 ∧ k = 0 ∧ 5 ≤ d ∧ 5 ≤ e ∧ (d+e = 12 ∨ d+e = 15)))) ∨
  (singles = 2 ∧ goal = 6 ∧ j = 0 ∧ k = 0 ∧ 3 ≤ d ∧ 3 ≤ e ∧ d+e = 13)

/-- What remains to be checked on a pair of words: its two labelled
replays together with the pencils at the baseline. -/
def Occurs (P : Finset Point) (l : Flat) : Prop :=
  let Q := off P l
  ∃ (X Y : Point → ℝ) (s d j e k g : ℕ) (a b : List Move) (L R M S : List Point),
    Frame Q X Y ∧ Paired X Q ∧ Allowed s d j e k g ∧
    (a,b) ∈ pairedWords s d j e k g ∧
    Replays Q (sector Q X Y) L R a ∧ Replays Q (sector Q X (fun a => -Y a)) M S b ∧
    L.toFinset = Q ∧ M.toFinset = Q ∧
    L.Pairwise (fun x y => X x < X y ∨ X x = X y ∧ Y x ≤ Y y) ∧
    M.Pairwise (fun x y => X x < X y ∨ X x = X y ∧ -Y x ≤ -Y y)

lemma quota_rich (T : Finset Flat)
    (hf : ∀ l ∈ T, l ∈ spanned P ∧ onLine Q l = onLine P l) (i : ℕ) :
    quota Q T i = (T ∩ rich P i).card := by
  unfold quota
  rw [← card_filter,← filter_mem_eq_inter]
  congr 1
  apply filter_congr
  intro l hl
  rw [mem_rich,(hf l hl).2,and_iff_right (hf l hl).1]

lemma path_bill (h : PathFor Q X Y goal) :
    goal ≤ 2 * quota Q (sector Q X Y) 2 + quota Q (sector Q X Y) 4 := by
  obtain ⟨L,R,_,_,_,e,w,_⟩ := h
  have hb := w.trace.1.bound
  rw [budget_eq,e,zero_add] at hb
  exact w.trace.2.trans hb

theorem clean_covered (hn : P.card = 20) (ht : orchardNumber P.card < N P 3)
    (hc : l ∈ cleanEdges P) : Occurs P l := by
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
  have h₂' := sum 2 (by decide)
  have h₄' := sum 4 (by decide)
  rw [card_erase_of_mem hl] at h₂'
  rw [erase_eq_of_notMem (show l ∉ rich P 4 from fun h => by
    have := (mem_rich.mp h).2
    have := (mem_rich.mp hl).2
    omega)] at h₄'
  have first := paired_path F px py ha hQ
  have second := paired_path F.neg px hb hb' hQ
  have p1 := path_bill first
  have p2 := path_bill second
  have rA (i : ℕ) : quota Q A i = (A ∩ rich P i).card :=
    quota_rich A (fun k hk =>
      ⟨(mem_erase.mp (hw k (mem_union_left _ hk)).1).2,(hw k (mem_union_left _ hk)).2⟩) i
  have rB (i : ℕ) : quota Q B i = (B ∩ rich P i).card :=
    quota_rich B (fun k hk =>
      ⟨(mem_erase.mp (hw k (mem_union_right _ hk)).1).2,(hw k (mem_union_right _ hk)).2⟩) i
  have hbud : Allowed (Q ∩ ∅).card (quota Q A 2) (quota Q A 4) (quota Q B 2) (quota Q B 4) 9 := by
    change 9 ≤ 2 * quota Q A 2 + quota Q A 4 at p1
    change 9 ≤ 2 * quota Q B 2 + quota Q B 4 at p2
    simp only [N,mem_insert,mem_singleton,Prod.mk.injEq] at hv
    simp only [rA,rB,inter_empty,card_empty] at p1 p2 ⊢
    refine Or.inl ⟨rfl,rfl,?_⟩
    rcases hv with h|h|h
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inr (Or.inr (by omega))
    omega
  obtain ⟨a,b,L,R,M,S,hit,tail⟩ := pair_covered (J := ∅) hQ px (by simpa [Paired] using py) first second
  exact ⟨X,Y,_,_,_,_,_,_,a,b,L,R,M,S,F,px,hbud,hit,tail⟩

theorem remaining_covered (hn : P.card = 20) (ht : orchardNumber P.card < N P 3)
    (hc : cleanEdges P = ∅) : ∃ l ∈ rich P 2, Occurs P l := by
  obtain ⟨ho,q,l,_,hl,⟨X,Y,b,c,F,px,hb,hc,bc,_,rows,first,second,full,cnt,lo,hi⟩,_⟩ :=
    short_paths hn ht hc
  have hl := (mem_filter.mp hl).1
  refine ⟨l,hl,?_⟩
  let Q := off P l
  let A := sector Q X Y
  let B := sector Q X (fun y => -Y y)
  have hQ : Q.card = 18 := by
    have := off_size P l
    rw [(mem_rich.mp hl).2] at this
    unfold Q
    omega
  have r (T : Finset Flat) (hs : T ⊆ A ∪ B) (i : ℕ) :
      quota Q T i = (T ∩ rich P i).card := by
    apply quota_rich
    intro k hk
    have h := hs hk
    obtain ⟨_,e,_⟩ := full k h
    have hq : k ∈ spanned Q := (mem_union.mp h).elim (fun h => (mem_filter.mp h).1)
      (fun h => (mem_filter.mp h).1)
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (Sweep.size hq)
    have he := join_eq hq (mem_onLine.mp hx).2 (mem_onLine.mp hy).2 ne
    change onLine Q k = onLine P k at e
    rw [e] at hx hy
    exact ⟨he ▸ join_mem (mem_onLine.mp hx).1 (mem_onLine.mp hy).1 ne,e⟩
  have e : rich P 4 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk
    have := three_limit hn ht ho k (mem_rich.mp hk).1
    have := (mem_rich.mp hk).2
    omega
  have hbud : Allowed (Q ∩ {b,c}).card (quota Q A 2) (quota Q A 4) (quota Q B 2) (quota Q B 4) 6 := by
    rw [inter_eq_right.mpr (insert_subset hb (singleton_subset_iff.mpr hc)),card_pair bc,
      r A subset_union_left, r A subset_union_left, r B subset_union_right, r B subset_union_right,
      e,inter_empty,inter_empty,card_empty]
    exact Or.inr ⟨rfl,rfl,rfl,rfl,lo,hi,cnt⟩
  obtain ⟨a,d,L,R,M,S,hit,tail⟩ := pair_covered (J := {b,c}) hQ px
    (by simpa only [mem_insert,mem_singleton] using rows) first second
  exact ⟨X,Y,_,_,_,_,_,_,a,d,L,R,M,S,F,px,hbud,hit,tail⟩

theorem twenty_covered (hn : P.card = 20) (ht : 57 < N P 3) :
    ∃ l ∈ rich P 2, Occurs P l := by
  have h : orchardNumber P.card < N P 3 := by
    rw [hn,show orchardNumber 20 = 57 by decide]
    exact ht
  rcases eq_empty_or_nonempty (cleanEdges P) with e|⟨l,hl⟩
  · exact remaining_covered hn h e
  exact ⟨l,(mem_filter.mp hl).1,clean_covered hn h hl⟩

#print axioms clean_covered
#print axioms remaining_covered
#print axioms twenty_covered
#check twenty_covered

end
end Orchard.Gaps.Words
