module

public import Orchard.Sweep

/-! A horizontal sweep counts thin wedges by their first finite endpoint.
At a strict first endpoint the opposite wire is the nearest wire on that side. -/
@[expose] public section
noncomputable section
namespace Orchard.Sweep
open Finset
open scoped Classical
variable {P : Finset Point} (W : Sweep P)

def Gap (a : Flat) (u : Bool) (p q : Point) : Prop :=
  W.k u p < W.k u q ∧ ∀ r ∈ onLine P a, W.k u p < W.k u r → W.k u q ≤ W.k u r

def Extreme (b : Flat) (u : Bool) (p : Point) : Prop :=
  ∀ r ∈ onLine P b, W.k u p ≤ W.k u r

def Nearest (b : Flat) (d u : Bool) (p q : Point) (strict : Prop) : Prop :=
  q ∈ P ∧ W.h d u b p < W.h d u b q ∧
    ∀ r ∈ P, W.h d u b p < W.h d u b r → r ≠ q →
      W.h d u b q ≤ W.h d u b r ∧ (strict → W.h d u b q < W.h d u b r)

variable {W} {p q r s : Point} {a b c : Flat} {d u : Bool}

lemma Nearest.uniq {i j : Prop} (h : W.Nearest b d u p q i) (h' : W.Nearest b (!d) (!u) s r j)
    (hj : j)
    (hb : b ∈ spanned P) (hp : p ∈ b) (hs : s ∈ b) : q = r := by
  have he := (W.at_iff hb hp d u).mpr hs
  unfold Nearest at h'
  simp only [h_not,he] at h'
  by_contra n
  exact ((h'.2.2 _ h.1 h.2.1 n).2 hj).not_ge (h.2.2 _ h'.1 h'.2.1 (Ne.symm n)).1

lemma k_inj (W : Sweep P) (u : Bool) (hp : p ∈ P) (hq : q ∈ P)
    (h : W.k u p = W.k u q) : p = q :=
  W.inj hp hq (by cases u <;> simpa [k,sign] using h)

lemma Extreme.uniq (h : W.Extreme b u p) (h' : W.Extreme b u q)
    (hp : p ∈ onLine P b) (hq : q ∈ onLine P b) : p = q :=
  W.k_inj u (mem_onLine.mp hp).1 (mem_onLine.mp hq).1 (le_antisymm (h _ hq) (h' _ hp))

lemma Gap.rev (h : W.Gap a u p q) :
    W.Gap a (!u) q p := by
  unfold Gap k
  simp only [sign_not,neg_lt_neg_iff,neg_le_neg_iff]
  refine ⟨h.1,?_⟩
  intro r hr he
  exact le_of_not_gt (fun e => he.not_ge (h.2 r hr e))

lemma wedge_core {strict : Prop} (g : W.Gap a u p q) (sp : W.Step d p a b)
    (hq' : q ∈ onLine P a)
    (bar : ∀ r ∈ P, W.h d u a q < W.h d u a r →
      W.h d u b q ≤ W.h d u b r ∧ (strict → W.h d u b q < W.h d u b r)) :
    W.Extreme b u p ∧ W.Nearest b d u p q strict := by
  have ha := sp.1
  have hp := (mem_onLine.mp sp.2.1).2
  have hq := mem_onLine.mp hq'
  have eq := (W.at_iff ha hp d u).mpr hq.2
  have lt := sp.2.2.2.2.1
  have tp := W.diff d u a b p
  have tq := W.diff d u a b q
  have he : W.h d u b p < W.h d u b q := by
    have := mul_lt_mul_of_pos_left g.1 (sub_pos.mpr lt)
    linarith
  constructor
  · intro r hr
    obtain ⟨hr,hr'⟩ := mem_onLine.mp hr
    have h := (W.at_iff sp.2.2.1 (mem_onLine.mp sp.2.2.2.1).2 d u).mpr hr'
    by_contra! hn
    have hh : W.h d u a q < W.h d u a r := by
      have := mul_lt_mul_of_pos_left hn (sub_pos.mpr lt)
      linarith [W.diff d u a b r]
    exact he.not_ge (h ▸ (bar _ hr hh).1)
  refine ⟨hq.1,he,?_⟩
  intro r hr hrp ne
  rcases lt_trichotomy (W.h d u a r) (W.h d u a p) with h|h|h
  · have e := sp.rev.barrier hr (show W.t (!d) b < W.t (!d) a from by simpa)
      le_rfl (u := !u) (by simpa)
    simp only [h_not] at e
    exact (h.not_ge e.1).elim
  · have hm := mem_onLine.mpr ⟨hr,(W.at_iff ha hp d u).mp h⟩
    have tr := W.diff d u a b r
    have hk : W.k u p < W.k u r := by
      by_contra! n
      have := mul_le_mul_of_nonneg_left n (sub_nonneg.mpr lt.le)
      linarith
    have hk' := lt_of_le_of_ne (g.2 _ hm hk) (fun e => ne (W.k_inj _ hr hq.1 e.symm))
    have := mul_lt_mul_of_pos_left hk' (sub_pos.mpr lt)
    exact ⟨by linarith, fun _ => by linarith⟩
  exact bar _ hr (eq.trans_lt h)

lemma wedge (g : W.Gap a u p q) (sp : W.Step d p a b) (sq : W.Step d q a c)
    (ht : W.t d b ≤ W.t d c) :
    W.Extreme b u p ∧ W.Nearest b d u p q (W.t d b < W.t d c) :=
  wedge_core g sp sq.2.1 fun _ hr => sq.barrier hr sp.2.2.2.2.1 ht

/-- An open ray stays strictly separated from any wire starting above it. -/
lemma wedge_end {strict : Prop} (g : W.Gap a u p q) (sp : W.Step d p a b)
    (hq : q ∈ onLine P a) (n : ¬ ∃ c, W.Step d q a c) :
    W.Extreme b u p ∧ W.Nearest b d u p q strict := by
  refine wedge_core g sp hq ?_
  intro r hr he
  have ne : q ≠ r := by intro eq; subst q; exact he.false
  let l := joinPair (q,r)
  have hl : l ∈ spanned P := join_mem (mem_onLine.mp hq).1 hr ne
  have hm : q ∈ l := left_mem_affineSpan_pair _ _ _
  have ht := no_step sp.1 hq n hl hm
  have hz := (W.at_iff hl hm d u (q := r)).mpr (right_mem_affineSpan_pair _ _ _)
  have hk : W.k u q < W.k u r := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht)
    linarith [W.diff d u l a q,W.diff d u l a r]
  have hv : W.h d u b q < W.h d u b r := by
    have := mul_lt_mul_of_pos_left hk (sub_pos.mpr sp.2.2.2.2.1)
    linarith [W.diff d u a b q,W.diff d u a b r]
  exact ⟨hv.le, fun _ => hv⟩

end Orchard.Sweep
