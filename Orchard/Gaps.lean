module

public import Orchard.Twenty

/-! Follow every other adjacent gap of a projection order. A reversal
of a strictly increasing triple cannot create a net gain in these gaps. -/
@[expose] public section
noncomputable section
namespace Orchard.Gaps
open Finset
open scoped Classical

variable {X Y : Point → ℝ} {L : List Point} {Q : Finset Point}

def rise (X : Point → ℝ) (a b : Point) : ℕ := if X a < X b then 1 else 0

def score (X : Point → ℝ) : List Point → ℕ
  | a :: b :: t => rise X a b + score X t
  | _ => 0

lemma rise_le (X : Point → ℝ) (a b : Point) : rise X a b ≤ 1 := by
  unfold rise
  split <;> omega

lemma cost₂ (X : Point → ℝ) (A B : List Point) (a b : Point) :
    score X (A ++ [b,a] ++ B) ≤ score X (A ++ [a,b] ++ B) + 2 := by
  induction A using List.twoStepInduction with
  | nil =>
    simp only [List.nil_append,List.cons_append,score]
    have := rise_le X b a
    omega
  | singleton x =>
    cases B with
    | nil =>
      simp only [List.cons_append,List.nil_append,score]
      have := rise_le X x b
      omega
    | cons z B =>
      simp only [List.cons_append,List.nil_append,score]
      have := rise_le X x b
      have := rise_le X a z
      omega
  | cons_cons x y A ih =>
    simp only [List.cons_append,score]
    omega

lemma cost₃ (A B : List Point) {a b c : Point} (hab : X a < X b) (hbc : X b < X c) :
    score X (A ++ [c,b,a] ++ B) ≤ score X (A ++ [a,b,c] ++ B) := by
  have h₁ : rise X a b = 1 := ite_eq_left hab
  have h₂ : rise X b c = 1 := ite_eq_left hbc
  have h₃ : rise X b a = 0 := ite_eq_right hab.not_gt
  have h₄ : rise X c b = 0 := ite_eq_right hbc.not_gt
  induction A using List.twoStepInduction with
  | nil =>
    cases B with
    | nil => simp [score,h₄]
    | cons z B =>
      simp only [List.nil_append,List.cons_append,score]
      have := rise_le X a z
      omega
  | singleton x =>
    simp only [List.cons_append,List.nil_append,score]
    have := rise_le X x c
    omega
  | cons_cons x y A ih =>
    simp only [List.cons_append,score]
    omega

lemma cost₄ (A B : List Point) {a b c d : Point} (hbc : X b < X c)
    (hab : X a < X b) (hcd : X c < X d) :
    score X (A ++ [d,c,b,a] ++ B) ≤ score X (A ++ [a,b,c,d] ++ B) + 1 := by
  have h₁ : rise X b c = 1 := ite_eq_left hbc
  have h₂ : rise X c b = 0 := ite_eq_right hbc.not_gt
  have h₃ : rise X b a = 0 := ite_eq_right hab.not_gt
  have h₄ : rise X d c = 0 := ite_eq_right hcd.not_gt
  induction A using List.twoStepInduction with
  | nil => simp [score,h₃,h₄]; omega
  | singleton x =>
    cases B with
    | nil =>
      simp only [List.cons_append,List.nil_append,score]
      have := rise_le X x d
      omega
    | cons z B =>
      simp only [List.cons_append,List.nil_append,score]
      have := rise_le X x d
      have := rise_le X a z
      omega
  | cons_cons x y A ih =>
    simp only [List.cons_append,score]
    omega

def cost (n : ℕ) := if n = 2 then 2 else if n = 4 then 1 else 0

lemma reverse_cost (A B : List Point) (hi : L.Pairwise fun a b => X a < X b)
    (hl : 2 ≤ L.length) (hu : L.length ≤ 4) :
    score X (A ++ L.reverse ++ B) ≤ score X (A ++ L ++ B) + cost L.length := by
  match L with
  | a :: b :: c :: d :: _ :: _ => simp at hu; omega
  | [a,b,c,d] =>
    simp only [List.pairwise_cons,List.forall_mem_cons] at hi
    exact cost₄ A B hi.2.1.1 hi.1.1 hi.2.2.1.1
  | [a,b,c] =>
    simp only [List.pairwise_cons,List.forall_mem_cons] at hi
    exact cost₃ A B hi.1.1 hi.2.1.1
  | [a,b] => exact cost₂ X A B a b
  | [] | [_] => simp at hl

def Paired (X : Point → ℝ) (Q : Finset Point) : Prop :=
  ∀ a ∈ Q, (Q.filter fun b => X b = X a).card = 2

lemma paired_score {f : Point → ℝ} (h : Paired f L.toFinset) (nd : L.Nodup)
    (hs : L.Pairwise fun a b => f a ≤ f b) {k : ℕ}
    (he : L.Pairwise fun a b => f a = f b → rise X a b = k) :
    2 * score X L = k * L.length := by
  induction L using List.twoStepInduction with
  | nil => simp [score]
  | singleton x => have hh := h x (by simp); have := card_filter_le (s := [x].toFinset) (fun y => f y = f x); simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,card_singleton] at this hh; omega
  | cons_cons a b t ih =>
    simp only [List.pairwise_cons,List.forall_mem_cons] at hs he
    have hc := h a (by simp)
    have hab : f a = f b := by
      by_contra ne
      have hl := lt_of_le_of_ne hs.1.1 ne
      have ho : ((a :: b :: t).toFinset.filter fun c => f c = f a) ⊆ {a} := by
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
    have hn := (List.nodup_cons.mp nd)
    have n : a ≠ b := by rintro rfl; exact hn.1 (by simp)
    have hf : ((a :: b :: t).toFinset.filter fun c => f c = f a) = {a,b} := by
      symm
      apply eq_of_subset_of_card_le
      · simp [insert_subset_iff,hab]
      rw [hc,card_pair n]
    have h' : Paired f t.toFinset := by
      intro c hm
      have ne : f c ≠ f a := by
        intro e
        have hl : c ∈ (a :: b :: t).toFinset.filter fun y => f y = f a :=
          mem_filter.mpr ⟨by simp [List.mem_toFinset.mp hm],e⟩
        rw [hf] at hl
        have h₁ := hn.1
        have h₂ := (List.nodup_cons.mp hn.2).1
        simp only [mem_insert,mem_singleton] at hl
        rcases hl with rfl|rfl <;> simp_all
      have hw := h c (by simp [List.mem_toFinset.mp hm])
      simpa [filter_insert,ne.symm,← hab] using hw
    have hw := ih h' (List.nodup_cons.mp hn.2).2 hs.2.2 he.2.2
    simp only [score,List.length_cons,he.1.1 hab,mul_add,mul_one]
    omega

end Orchard.Gaps
