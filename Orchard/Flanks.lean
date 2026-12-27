module

public import Orchard.SearchPath

/-! A small closed interval containing the exceptional rows leaves
at least six aligned pairs at the ends of an eighteen-element list. -/
@[expose] public section
noncomputable section
namespace Orchard.Gaps
open Finset
open scoped Classical
variable {Q : Finset Point} {X Y : Point → ℝ} {R : List Point} {u v : ℝ}

def Strip (Q : Finset Point) (Y : Point → ℝ) (u v : ℝ) : Prop :=
  (Q.filter fun a => (Y a-u)*(Y a-v) ≤ 0).card ≤ 7 ∧
  ∀ a ∈ Q, 0 < (Y a-u)*(Y a-v) → (Q.filter fun b => Y b = Y a).card = 2

lemma Strip.neg (h : Strip Q Y u v) : Strip Q (fun a => -Y a) (-u) (-v) := by
  have e (a) : (-Y a - -u)*(-Y a - -v) = (Y a-u)*(Y a-v) := by ring
  simpa only [Strip,e,neg_inj] using h

lemma score_add (X : Point → ℝ) (A B : List Point) (he : A.length % 2 = 0) :
    score X (A ++ B) = score X A + score X B := by
  induction A using List.twoStepInduction with
  | nil => simp [score]
  | singleton => simp at he
  | cons_cons a b t ih =>
    simp only [List.length_cons] at he
    simp only [List.cons_append,score,ih (by omega),add_assoc]

private lemma flank {A : List Point} (h : Strip Q Y u v)
    (ha : A.toFinset ⊆ Q)
    (ho : ∀ a ∈ A, 0 < (Y a-u)*(Y a-v))
    (hc : ∀ a ∈ A, ∀ b ∈ Q, Y b = Y a → b ∈ A)
    (nd : A.Nodup)
    (hs : A.Pairwise fun a b => Y a ≤ Y b ∧ (Y a = Y b → X a < X b)) :
    2*score X A = A.length := by
  have hp : Paired Y A.toFinset := by
    intro a hm
    have eq : (A.toFinset.filter fun b => Y b = Y a) = Q.filter fun b => Y b = Y a := by
      apply Subset.antisymm (filter_subset_filter _ ha)
      intro b hb
      obtain ⟨hb,he⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr (hc a (List.mem_toFinset.mp hm) b hb he),he⟩
    rw [eq,h.2 a (ha hm) (ho a (List.mem_toFinset.mp hm))]
  simpa only [one_mul] using paired_score (X := X) hp nd (hs.imp fun h => h.1)
    (k := 1) (hs.imp (fun r e => ite_eq_left (r.2 e)))

lemma Strip.six (h : Strip Q Y u v) (hn : Q.card = 18)
    (he : R.toFinset = Q) (nd : R.Nodup)
    (hr : R.Pairwise fun a b => Y a ≤ Y b ∧ (Y a = Y b → X a < X b)) :
    6 ≤ score X R := by
  obtain ⟨A,B,C,rfl,ha,hb,hc⟩ := split_level (min u v) (hr.imp fun h => h.1)
  obtain ⟨D,E,F,rfl,hd,he',hf⟩ := split_level (max u v)
    ((List.pairwise_append.mp hr).2.1.imp fun h => h.1)
  let M := B ++ D ++ E
  have hM (x) (hx : x ∈ M) : min u v ≤ Y x ∧ Y x ≤ max u v := by
    simp only [M,List.mem_append] at hx
    rcases hx with (hx|hx)|hx
    · rw [hb x hx]; exact ⟨le_rfl,min_le_max⟩
    · exact ⟨(hc x (by simp [hx])).le,(hd x hx).le⟩
    exact ⟨(hc x (by simp [hx])).le,(he' x hx).le⟩
  have eq : A ++ B ++ (D ++ E ++ F) = A ++ M ++ F := by simp [M]
  rw [eq] at he nd hr ⊢
  have size := List.toFinset_card_of_nodup nd
  rw [he,List.length_append,List.length_append] at size
  have mem (x) : x ∈ Q ↔ x ∈ A ∨ x ∈ M ∨ x ∈ F := by
    rw [← he,List.mem_toFinset,List.mem_append,List.mem_append,or_assoc]
  obtain ⟨⟨na,nm,_⟩,nf,_⟩ := List.nodup_append.mp nd |>.imp_left List.nodup_append.mp
  obtain ⟨⟨sa,_,_⟩,sf,_⟩ := List.pairwise_append.mp hr |>.imp_left List.pairwise_append.mp
  have ma : M.toFinset ⊆ Q.filter fun a => (Y a-u)*(Y a-v) ≤ 0 := by
    intro x hx
    have hx := List.mem_toFinset.mp hx
    refine mem_filter.mpr ⟨(mem x).mpr (.inr (.inl hx)),?_⟩
    have := hM x hx
    rcases le_total u v with g|g
    · rw [min_eq_left g,max_eq_right g] at this
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr this.1) (sub_nonpos.mpr this.2)
    rw [min_eq_right g,max_eq_left g] at this
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr this.2) (sub_nonneg.mpr this.1)
  have ml := (card_le_card ma).trans h.1
  rw [List.toFinset_card_of_nodup nm] at ml
  have al : 2*score X A = A.length := by
    refine flank h (fun x hx => (mem x).mpr (.inl (List.mem_toFinset.mp hx))) ?_ ?_ na sa
    · intro x hx
      obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (ha x hx)
      exact mul_pos_of_neg_of_neg (sub_neg.mpr h₁) (sub_neg.mpr h₂)
    intro x hx y hy e
    rcases (mem y).mp hy with hy|hy|hy
    · exact hy
    · exact ((ha x hx).not_ge (e ▸ (hM y hy).1)).elim
    exact ((ha x hx).not_ge (e ▸ min_le_max.trans (hf y hy).le)).elim
  have fl : 2*score X F = F.length := by
    refine flank h (fun x hx => (mem x).mpr (.inr (.inr (List.mem_toFinset.mp hx)))) ?_ ?_ nf sf
    · intro x hx
      obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (hf x hx)
      exact mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)
    intro x hx y hy e
    rcases (mem y).mp hy with hy|hy|hy
    · exact ((hf x hx).not_ge (e ▸ (ha y hy).le.trans min_le_max)).elim
    · exact ((hf x hx).not_ge (e ▸ (hM y hy).2)).elim
    exact hy
  rw [score_add X (A ++ M) F (by rw [List.length_append]; omega),
    score_add X A M (by omega)]
  omega

end Orchard.Gaps
