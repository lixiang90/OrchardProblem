module

public import Orchard.Wiring

/-! Two paired directions give separate lower bounds on the lines
of each slope sign. Use a chart in which these directions are the axes. -/
@[expose] public section
noncomputable section
namespace Orchard.Gaps
open Finset
open scoped Classical
variable {X Y : Point → ℝ} {L : List Point} {Q : Finset Point} {a b : Point}

structure Frame (Q : Finset Point) (X Y : Point → ℝ) : Prop where
  inj : ∀ a ∈ Q, ∀ b ∈ Q, X a = X b → Y a = Y b → a = b
  line : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∀ c ∈ Q,
    c ∈ joinPair (a,b) ↔ (X a-X b)*(Y a-Y c) = (X a-X c)*(Y a-Y b)

lemma Frame.neg (F : Frame Q X Y) : Frame Q X (fun a => -Y a) := by
  refine ⟨fun a ha b hb e h => F.inj a ha b hb e (neg_injective h),?_⟩
  intro a ha b hb ne c hc
  rw [F.line a ha b hb ne c hc]
  simp only [← neg_sub',mul_neg,neg_inj]

def sector (Q : Finset Point) (X Y : Point → ℝ) :=
  (spanned Q).filter fun l => ∃ t : ℝ, 0 < t ∧ ∃ z : ℝ,
    ∀ a ∈ Q, height X Y t a = z ↔ a ∈ l

lemma inversion (F : Frame Q X Y) (ha : a ∈ Q) (hb : b ∈ Q) (hx : X a < X b)
    (hy : Y b < Y a) : joinPair (a,b) ∈ sector Q X Y := by
  have ne : a ≠ b := fun e => hx.ne (congrArg X e)
  let t := (X b-X a)/(Y a-Y b)
  have h : 0 < t := div_pos (sub_pos.mpr hx) (sub_pos.mpr hy)
  refine mem_filter.mpr ⟨join_mem ha hb ne,t,h,height X Y t a,?_⟩
  intro c hc
  rw [F.line a ha b hb ne c hc]
  have he : height X Y t c - height X Y t a =
      ((X a-X b)*(Y a-Y c)-(X a-X c)*(Y a-Y b))/(Y a-Y b) := by
    unfold height t
    field_simp
    ring
  rw [← sub_eq_zero,he,div_eq_zero_iff]
  simp only [sub_eq_zero,hy.ne',or_false]

lemma sector_slope {l : Flat} (F : Frame Q X Y) (h : l ∈ sector Q X Y)
    (ha : a ∈ onLine Q l) (hb : b ∈ onLine Q l) (n : a ≠ b) :
    X a < X b ∧ Y b < Y a ∨ X b < X a ∧ Y a < Y b := by
  obtain ⟨_,t,ht,z,hz⟩ := mem_filter.mp h
  obtain ⟨ha,h₁⟩ := mem_onLine.mp ha
  obtain ⟨hb,h₂⟩ := mem_onLine.mp hb
  have e := ((hz a ha).mpr h₁).trans ((hz b hb).mpr h₂).symm
  unfold height at e
  rcases lt_trichotomy (Y a) (Y b) with h|h|h
  · exact Or.inr ⟨by linarith [mul_lt_mul_of_pos_left h ht],h⟩
  · rw [h] at e
    exact (n (F.inj a ha b hb (add_right_cancel e) h)).elim
  exact Or.inl ⟨by linarith [mul_lt_mul_of_pos_left h ht],h⟩

lemma opposite (F : Frame Q X Y) :
    Disjoint (sector Q X Y) (sector Q X (fun a => -Y a)) := by
  apply disjoint_left.mpr
  intro l hl hk
  obtain ⟨a,ha,b,hb,n⟩ := one_lt_card.mp (Sweep.size (mem_filter.mp hl).1)
  have h := sector_slope F hl ha hb n
  have h' := sector_slope F.neg hk ha hb n
  simp only [neg_lt_neg_iff] at h'
  grind

/-- Initial and terminal orders of one half of the enumeration.
This statement also applies to the branches with two singleton rows. -/
theorem sector_trace (F : Frame Q X Y)
    (h₄ : ∀ l ∈ sector Q X Y, (onLine Q l).card ≤ 4) :
    ∃ L R : List Point, L.toFinset = Q ∧ L.Nodup ∧
      L.Pairwise (fun a b => X a < X b ∨ X a = X b ∧ Y a ≤ Y b) ∧
      Trace Q X (sector Q X Y) L R ∧ R.toFinset = Q ∧ R.Nodup ∧
      R.Pairwise (fun a b => Y a ≤ Y b ∧ (Y a = Y b → X a < X b)) := by
  let r := fun a b => decide (X a < X b ∨ X a = X b ∧ Y a ≤ Y b)
  let L := Q.toList.mergeSort r
  have tr : ∀ a b c, r a b → r b c → r a c := by
    simp only [r,decide_eq_true_eq]
    intros
    grind
  have tot : ∀ a b, (r a b || r b a) = true := by
    simp only [r,Bool.or_eq_true,decide_eq_true_eq]
    intros
    grind
  have hq : L.toFinset = Q := by
    ext
    rw [List.mem_toFinset,(List.mergeSort_perm Q.toList r).mem_iff,mem_toList]
  have nd : L.Nodup := (List.mergeSort_perm Q.toList r).symm.nodup (nodup_toList Q)
  have hs : L.Pairwise (fun a b => X a < X b ∨ X a = X b ∧ Y a ≤ Y b) :=
    (List.pairwise_mergeSort tr tot Q.toList).imp (fun h => of_decide_eq_true h)
  have hoc : ∀ a ∈ L, a ∈ Q := fun a ha => hq ▸ List.mem_toFinset.mpr ha
  have h : L.Pairwise (Before X Y (sector Q X Y) 0) := by
    apply (List.pairwise_and_iff.mpr ⟨hs,nd⟩).imp_of_mem
    intro a b ha hb h
    obtain ⟨hr,ne⟩ := h
    have h₁ := hoc a ha
    have h₂ := hoc b hb
    have hle : X a ≤ X b := hr.elim le_of_lt (fun h => h.1.le)
    refine ⟨ne,by simpa [height] using hle,fun h => lt_of_le_of_ne hle (fun e =>
      ne (F.inj _ h₁ _ h₂ e h)),fun h => inversion F h₁ h₂ ?_ h,?_⟩
    · exact hr.resolve_right (fun e => h.not_ge e.2)
    intro l hl hal hbl
    exact ((sector_slope F hl (mem_onLine.mpr ⟨h₁,hal⟩) (mem_onLine.mpr ⟨h₂,hbl⟩)
      ne).resolve_right fun h => hle.not_gt h.1).1
  choose! t ht hv using (fun l (hl : l ∈ sector Q X Y) => (mem_filter.mp hl).2)
  have ev : Events Q X Y (sector Q X Y) t :=
    fun l hl => ⟨(mem_filter.mp hl).1,h₄ l hl,ht l hl,hv l hl⟩
  obtain ⟨R,hR⟩ := trace_of_events ev (fun l hl => (ht l hl).le) hq h
  exact ⟨L,R,hq,nd,hs,hR⟩

theorem half (F : Frame Q X Y) (hx : Paired X Q) (hy : Paired Y Q)
    (h₄ : ∀ l ∈ sector Q X Y, (onLine Q l).card ≤ 4) :
    Q.card ≤ 2 * ∑ l ∈ sector Q X Y, cost (onLine Q l).card := by
  obtain ⟨L,R,hq,nd,hs,w,he,nd',hr⟩ := sector_trace F h₄
  have hp := paired_score (X := X) (k := 0) (show Paired X L.toFinset by rwa [hq]) nd
    (hs.imp (fun h => h.elim le_of_lt (fun h => h.1.le)))
    (hs.imp (fun _ e => ite_eq_right (not_lt.mpr e.ge)))
  have hy' : Paired Y R.toFinset := by rwa [he]
  have hu := paired_score (X := X) hy' nd' (hr.imp fun h => h.1)
    (k := 1) (hr.imp (fun r e => ite_eq_left (r.2 e)))
  have := w.bound
  have hlen := List.toFinset_card_of_nodup nd'
  rw [he] at hlen
  omega

end Orchard.Gaps
