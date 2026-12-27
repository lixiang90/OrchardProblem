module

public import Orchard.Gaps

/-! The order for X + tY, t ≥ 0, is obtained by reversing tied blocks.
Unrelated blocks can have identical times. -/
@[expose] public section
noncomputable section
namespace Orchard.Gaps
open Finset
open scoped Classical
variable {X Y : Point → ℝ} {L : List Point} {Q : Finset Point}

def height (X Y : Point → ℝ) (t : ℝ) (a : Point) := X a + t * Y a

lemma split_level {f : Point → ℝ} (z : ℝ) (hs : L.Pairwise fun a b => f a ≤ f b) :
    ∃ A B C : List Point, L = A ++ B ++ C ∧
      (∀ a ∈ A, f a < z) ∧ (∀ a ∈ B, f a = z) ∧ (∀ a ∈ C, z < f a) := by
  induction L with
  | nil => exact ⟨[],[],[],rfl,by simp⟩
  | cons x t ih =>
    obtain ⟨hl,hr⟩ := List.pairwise_cons.mp hs
    rcases lt_trichotomy (f x) z with hx|hx|hx
    · obtain ⟨A,B,C,rfl,ha,hb,hc⟩ := ih hr
      exact ⟨x::A,B,C,rfl,List.forall_mem_cons.mpr ⟨hx,ha⟩,hb,hc⟩
    · obtain ⟨A,B,C,rfl,ha,hb,hc⟩ := ih hr
      have hz : A = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        exact fun a h => (ha a h).not_ge (hx ▸ hl a (by simp [h]))
      subst A
      exact ⟨[],x::B,C,rfl,by simp,List.forall_mem_cons.mpr ⟨hx,hb⟩,hc⟩
    exact ⟨[],[],x::t,rfl,by simp,by simp,
      List.forall_mem_cons.mpr ⟨hx,fun a h => hx.trans_le (hl a h)⟩⟩

lemma replace_middle {A B C : List Point} {r s : Point → Point → Prop}
    (h : (A ++ B ++ C).Pairwise r)
    (hout : ∀ a ∈ A ++ B ++ C, ∀ b ∈ A ++ B ++ C,
      (a ∈ A ∨ b ∈ C) → r a b → s a b)
    (hin : ∀ a ∈ B, ∀ b ∈ B, r a b → s b a) :
    (A ++ B.reverse ++ C).Pairwise s := by
  simp only [List.pairwise_append,List.pairwise_reverse,List.mem_append,List.mem_reverse] at *
  obtain ⟨⟨ha,hb,hab⟩,hc,hac⟩ := h
  exact ⟨⟨ha.imp_of_mem (fun _ _ r => hout _ (by tauto) _ (by tauto) (by tauto) r),
      hb.imp_of_mem (fun a b r => hin _ a _ b r),
      fun a h₁ b h₂ => hout _ (by tauto) _ (by tauto) (by tauto) (hab a h₁ b h₂)⟩,
    hc.imp_of_mem (fun _ _ r => hout _ (by tauto) _ (by tauto) (by tauto) r),
    fun a h₁ b h₂ => hout _ (by tauto) _ (by tauto) (by tauto) (hac a h₁ b h₂)⟩

def Before (X Y : Point → ℝ) (T : Finset Flat) (s : ℝ) (a b : Point) : Prop :=
  a ≠ b ∧ height X Y s a ≤ height X Y s b ∧
  (Y a = Y b → X a < X b) ∧
  (Y b < Y a → joinPair (a,b) ∈ T) ∧
  (∀ l ∈ T, a ∈ l → b ∈ l → X a < X b)

def Events (Q : Finset Point) (X Y : Point → ℝ) (T : Finset Flat) (t : Flat → ℝ) :=
  ∀ l ∈ T, l ∈ spanned Q ∧ (onLine Q l).card ≤ 4 ∧ 0 < t l ∧
    ∃ z : ℝ, ∀ a ∈ Q, height X Y (t l) a = z ↔ a ∈ l

variable {T : Finset Flat} {t : Flat → ℝ} {s : ℝ} {a b : Point}

lemma sorted_next (h : Before X Y T s a b) (ha : a ∈ Q) (hb : b ∈ Q)
    (ev : Events Q X Y T t) {u : ℝ} (hs : s ≤ u) (hu : ∀ l ∈ T, u ≤ t l) :
    height X Y u a ≤ height X Y u b := by
  rcases le_or_gt (Y a) (Y b) with hy|hy
  · have hi := h.2.1
    unfold height at *
    nlinarith only [hi,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hy)]
  have hj := h.2.2.2.1 hy
  obtain ⟨z,hz⟩ := (ev _ hj).2.2.2
  have he := ((hz a ha).mpr (left_mem_affineSpan_pair _ _ _)).trans
    ((hz b hb).mpr (right_mem_affineSpan_pair _ _ _)).symm
  unfold height at he ⊢
  nlinarith only [he,mul_nonneg (sub_nonneg.mpr (hu _ hj)) (sub_nonneg.mpr hy.le)]

/-- The exact sequence of contiguous reversals, with a label for each
line. A line is consumed once, with precisely its incident points. -/
inductive Trace (Q : Finset Point) (X : Point → ℝ) :
    Finset Flat → List Point → List Point → Prop where
  | done (R) : Trace Q X ∅ R R
  | step {T : Finset Flat} {l : Flat} {A B C R : List Point}
      (hl : l ∈ T) (he : B.toFinset = onLine Q l)
      (hlen : B.length = (onLine Q l).card)
      (h₂ : 2 ≤ B.length) (h₄ : B.length ≤ 4)
      (hi : B.Pairwise fun a b => X a < X b)
      (tail : Trace Q X (T.erase l) (A ++ B.reverse ++ C) R) :
      Trace Q X T (A ++ B ++ C) R

lemma Trace.bound {R : List Point} (w : Trace Q X T L R) :
    score X R ≤ score X L + ∑ l ∈ T, cost (onLine Q l).card := by
  induction w with
  | done => simp
  | @step T l A B C R hl _ hlen h₂ h₄ hi _ ih =>
    have hr := reverse_cost A C hi h₂ h₄
    rw [hlen] at hr
    rw [← add_sum_erase _ _ hl]
    omega

/-- Resolve simultaneous events on disjoint blocks one at a time.
No assumption on the multiplicities of the terminal rows is needed. -/
lemma trace_of_events (ev : Events Q X Y T t)
    (hs : ∀ l ∈ T, s ≤ t l) (hq : L.toFinset = Q)
    (h : L.Pairwise (Before X Y T s)) :
    ∃ R, Trace Q X T L R ∧ R.toFinset = Q ∧ R.Nodup ∧
      R.Pairwise (fun a b => Y a ≤ Y b ∧ (Y a = Y b → X a < X b)) := by
  induction T using Finset.strongInductionOn generalizing s L with
  | _ T ih =>
  have nd : L.Nodup := h.imp (fun hr => hr.1)
  by_cases hn : T.Nonempty
  · obtain ⟨l,hl,hmin⟩ := exists_min_image T t hn
    obtain ⟨hℓ,h₄,ht,z,hz⟩ := ev l hl
    have hq' : ∀ a ∈ L, a ∈ Q := fun _ hm => hq ▸ List.mem_toFinset.mpr hm
    have ho : L.Pairwise (fun a b => height X Y (t l) a ≤ height X Y (t l) b) :=
      h.imp_of_mem (fun ha hb hr => sorted_next hr (hq' _ ha) (hq' _ hb) ev (hs l hl) hmin)
    obtain ⟨A,B,C,rfl,ha,hb,hc⟩ := split_level z ho
    have hB (x) (hx : x ∈ B) : x ∈ l :=
      (hz x (hq' x (by simp [hx]))).mp (hb _ hx)
    have he : B.toFinset = onLine Q l := by
      ext x
      rw [List.mem_toFinset,mem_onLine]
      constructor
      · exact fun hx => ⟨hq' _ (by simp [hx]),hB _ hx⟩
      rintro ⟨hx,hxl⟩
      have hm : x ∈ A ++ B ++ C := List.mem_toFinset.mp (hq.symm ▸ hx)
      have hx' := (hz _ hx).mpr hxl
      simp only [List.mem_append] at hm
      rcases hm with (hm|hm)|hm
      · exact ((ha _ hm).ne hx').elim
      · exact hm
      exact ((hc _ hm).ne hx'.symm).elim
    have hlen : B.length = (onLine Q l).card := by
      have hn : B.Nodup := (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1
      rw [← he,List.toFinset_card_of_nodup hn]
    have hi : B.Pairwise fun a b => X a < X b :=
      (List.pairwise_append.mp (List.pairwise_append.mp h).1).2.1.imp_of_mem
        (fun h₁ h₂ r => r.2.2.2.2 l hl (hB _ h₁) (hB _ h₂))
    have hh : (A ++ B.reverse ++ C).Pairwise (Before X Y (T.erase l) (t l)) := by
      apply replace_middle h
      · intro a h₁ b h₂ hor r
        refine ⟨r.1,sorted_next r (hq' _ h₁) (hq' _ h₂) ev (hs l hl) hmin,
          r.2.2.1,fun y => mem_erase.mpr ⟨?_,r.2.2.2.1 y⟩,
          fun m hm => r.2.2.2.2 m (mem_erase.mp hm).2⟩
        intro e
        have h₃ := (hz a (hq' _ h₁)).mpr (e ▸ (left_mem_affineSpan_pair ℝ a b : a ∈ joinPair (a,b)))
        have h₄ := (hz b (hq' _ h₂)).mpr (e ▸ (right_mem_affineSpan_pair ℝ a b : b ∈ joinPair (a,b)))
        exact hor.elim (fun h => (ha a h).ne h₃) (fun h => (hc b h).ne h₄.symm)
      intro a h₁ b h₂ r
      have h₃ := hB a h₁
      have h₄ := hB b h₂
      have lt := r.2.2.2.2 l hl h₃ h₄
      have eq := (hb a h₁).trans (hb b h₂).symm
      have lt' : Y b < Y a := by
        by_contra! h
        unfold height at eq
        linarith [mul_le_mul_of_nonneg_left h ht.le]
      refine ⟨r.1.symm,eq.symm.le,fun h => (lt'.ne h).elim,fun h => (lt'.not_gt h).elim,?_⟩
      intro m hm hbm ham
      obtain ⟨ne,hm⟩ := mem_erase.mp hm
      exact (ne ((join_eq (ev _ hm).1 ham hbm r.1).symm.trans (join_eq hℓ h₃ h₄ r.1))).elim
    have he' : (A ++ B.reverse ++ C).toFinset = Q := by
      simpa only [List.toFinset_append,List.toFinset_reverse] using hq
    have hh' := ih (T.erase l) (erase_ssubset hl) (fun _ hm => ev _ (mem_erase.mp hm).2)
      (fun _ hm => hmin _ (mem_erase.mp hm).2) he' hh
    obtain ⟨R,w,hR⟩ := hh'
    exact ⟨R,.step hl he hlen (by rw [hlen]; exact Sweep.size hℓ) (by omega) hi w,hR⟩
  rw [not_nonempty_iff_eq_empty.mp hn] at h ⊢
  exact ⟨_,.done _,hq,nd,h.imp fun r =>
    ⟨le_of_not_gt fun g => notMem_empty _ (r.2.2.2.1 g),r.2.2.1⟩⟩

lemma progress (hy : Paired Y Q) (ev : Events Q X Y T t)
    (hs : ∀ l ∈ T, s ≤ t l) (hq : L.toFinset = Q)
    (h : L.Pairwise (Before X Y T s)) :
    Q.card ≤ 2 * (score X L + ∑ l ∈ T, cost (onLine Q l).card) := by
  obtain ⟨R,w,he,nd,hr⟩ := trace_of_events ev hs hq h
  have hy' : Paired Y R.toFinset := by rwa [he]
  have hp := paired_score (X := X) hy' nd (hr.imp fun h => h.1)
    (k := 1) (hr.imp (fun r e => ite_eq_left (r.2 e)))
  have := w.bound
  have hlen := List.toFinset_card_of_nodup nd
  rw [he] at hlen
  omega

end Orchard.Gaps
