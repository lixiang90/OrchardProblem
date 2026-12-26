module

public import Orchard.Rotation

/-! Affine wiring diagram for a real point set. Times of unrelated events
need not be distinct. Along every single wire they are distinct. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical

structure Sweep (P : Finset Point) where
  X : Point → ℝ
  inj : Set.InjOn X P
  time : Flat → ℝ
  level : Flat → ℝ
  hit : ∀ l ∈ spanned P, ∀ p : Point, p ∈ l ↔ p.2 + time l * X p = level l

namespace Sweep
variable {P : Finset Point}

theorem exists_sweep (P : Finset Point) : Nonempty (Sweep P) := by
  let bad := P.offDiag.image fun x => (x.2.1-x.1.1)/(x.1.2-x.2.2)
  obtain ⟨s,hs⟩ := Infinite.exists_notMem_finset bad
  let X : Point → ℝ := fun p => p.1+s*p.2
  have hi : Set.InjOn X P := by
    intro a ha b hb h
    change a.1+s*a.2 = b.1+s*b.2 at h
    by_contra n
    have ne : a.2-b.2 ≠ 0 := by
      intro e
      have := sub_eq_zero.mp e
      rw [this] at h
      exact n (Prod.ext (add_right_cancel h) this)
    exact hs (mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,n⟩,
      (div_eq_iff ne).mpr (by dsimp; linarith)⟩)
  have hh : ∀ l ∈ spanned P, ∃ t v : ℝ,
      ∀ p : Point, p ∈ l ↔ p.2 + t * X p = v := by
    intro l hl
    obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hl
    obtain ⟨ha,hb,n⟩ := mem_offDiag.mp h
    have hn : X b-X a ≠ 0 := sub_ne_zero.mpr (fun e => n (hi ha hb e.symm))
    refine ⟨(a.2-b.2)/(X b-X a),a.2+(a.2-b.2)/(X b-X a)*X a,?_⟩
    intro p
    rw [mem_iff_area n,← sub_eq_zero (a := p.2+_)]
    have e : (p.2+(a.2-b.2)/(X b-X a)*X p-(a.2+(a.2-b.2)/(X b-X a)*X a)) *
        (X b-X a) = area a b p := by
      field_simp
      simp [X,area]
      ring
    change area a b p = 0 ↔ _
    rw [← e,mul_eq_zero_iff_right hn]
  choose! t v h using hh
  exact ⟨⟨X,hi,t,v,h⟩⟩

def sign (b : Bool) (x : ℝ) : ℝ := if b then x else -x
@[simp] lemma sign_not (b : Bool) (x : ℝ) : sign (!b) x = -sign b x := by cases b <;> simp [sign]
@[simp] lemma sign_neg (b : Bool) (x : ℝ) : sign b (-x) = -sign b x := by cases b <;> simp [sign]

variable (W : Sweep P)
def t (d : Bool) (l : Flat) := sign d (W.time l)
def k (u : Bool) (p : Point) := sign u (W.X p)
def h (d u : Bool) (l : Flat) (p : Point) := sign u (sign d (p.2 + W.time l * W.X p))

@[simp] lemma t_not (d l) : W.t (!d) l = -W.t d l := sign_not _ _
@[simp] lemma h_not (d u l p) : W.h (!d) (!u) l p = W.h d u l p := by simp [h]
lemma diff (d u a b p) : W.h d u b p - W.h d u a p =
    (W.t d b - W.t d a) * W.k u p := by
  cases d <;> cases u <;> simp [k,h,t,sign] <;> ring

variable {W} {a b c : Flat} {p q r : Point} {d u : Bool}
lemma at_iff (W : Sweep P) (ha : a ∈ spanned P) (hp : p ∈ a) (d u) :
    W.h d u a q = W.h d u a p ↔ q ∈ a := by
  have he := (W.hit _ ha _).mp hp
  rw [W.hit _ ha q]
  cases d <;> cases u <;> simp [h,sign,he] <;> constructor <;> intro <;> linarith

lemma tie (ha : a ∈ spanned P) (hb : b ∈ spanned P) (hp : p ∈ a) (hq : p ∈ b)
    (ht : W.t d a = W.t d b) : a = b := by
  have he : W.time a = W.time b := by cases d <;> simpa [t,sign] using ht
  have hl : W.level a = W.level b := by
    rw [← (W.hit _ ha p).mp hp,← (W.hit _ hb p).mp hq,he]
  ext x
  rw [W.hit _ ha _,W.hit _ hb _,he,hl]

def Step (d : Bool) (p : Point) (a b : Flat) : Prop :=
  a ∈ spanned P ∧ p ∈ onLine P a ∧ b ∈ spanned P ∧ p ∈ onLine P b ∧
  W.t d a < W.t d b ∧
    ∀ c ∈ spanned P, p ∈ c → W.t d a < W.t d c → W.t d b ≤ W.t d c

lemma Step.rev (s : W.Step d p a b) : W.Step (!d) p b a := by
  obtain ⟨ha,hp,hb,hq,lt,he⟩ := s
  refine ⟨hb,hq,ha,hp,by simpa,?_⟩
  intro c hc hr h
  simp only [t_not,neg_lt_neg_iff,neg_le_neg_iff] at h ⊢
  exact le_of_not_gt (fun e => h.not_ge (he c hc hr e))

lemma Step.uniq (s : W.Step d p a b) (s' : W.Step d p a c) : b = c := by
  obtain ⟨_,_,hb,hp,lt,h⟩ := s
  obtain ⟨_,_,hc,hq,lt',h'⟩ := s'
  exact tie hb hc (mem_onLine.mp hp).2 (mem_onLine.mp hq).2
    (le_antisymm (h _ hc (mem_onLine.mp hq).2 lt') (h' _ hb (mem_onLine.mp hp).2 lt))

lemma no_step (ha : a ∈ spanned P) (hp : p ∈ onLine P a)
    (n : ¬ ∃ b, W.Step d p a b) (hb : b ∈ spanned P) (hq : p ∈ b) :
    W.t d b ≤ W.t d a := by
  by_contra! lt
  let S := (spanned P).filter fun l => p ∈ l ∧ W.t d a < W.t d l
  obtain ⟨c,hc,hmin⟩ := exists_min_image S (W.t d) ⟨b,mem_filter.mpr ⟨hb,hq,lt⟩⟩
  obtain ⟨hc,hr,e⟩ := mem_filter.mp hc
  exact n ⟨c,ha,hp,hc,mem_onLine.mpr ⟨(mem_onLine.mp hp).1,hr⟩,e,
    fun l hl hm he => hmin l (mem_filter.mpr ⟨hl,hm,he⟩)⟩

lemma Step.barrier (s : W.Step d p a c) (hr : r ∈ P)
    (hab : W.t d a < W.t d b) (hbc : W.t d b ≤ W.t d c)
    (h₀ : W.h d u a p < W.h d u a r) :
    W.h d u b p ≤ W.h d u b r ∧
    (W.t d b < W.t d c → W.h d u b p < W.h d u b r) := by
  obtain ⟨_,hp,_,_,_,he⟩ := s
  by_cases lt : W.h d u b p < W.h d u b r
  · exact ⟨lt.le,fun _ => lt⟩
  have h₁ := W.diff d u a b p
  have h₂ := W.diff d u a b r
  have hk : W.k u r < W.k u p := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab.le)
    linarith
  have ne : p ≠ r := fun h => (h ▸ hk : W.k u r < W.k u r).false
  let m := joinPair (p,r)
  have hm : m ∈ spanned P := join_mem (mem_onLine.mp hp).1 hr ne
  have hm' : p ∈ m := left_mem_affineSpan_pair _ _ _
  have eq := (W.at_iff hm hm' d u (q := r)).mpr (right_mem_affineSpan_pair _ _ _)
  have h₃ := W.diff d u a m p
  have h₄ := W.diff d u a m r
  have hh : W.t d a < W.t d m := by
    by_contra! h
    have := mul_le_mul_of_nonpos_left hk.le (sub_nonpos.mpr h)
    linarith
  have h₅ := he m hm hm' hh
  have h₆ := W.diff d u b m p
  have h₇ := W.diff d u b m r
  have := mul_le_mul_of_nonneg_left hk.le (sub_nonneg.mpr (hbc.trans h₅))
  refine ⟨by linarith,?_⟩
  intro hc
  have := mul_lt_mul_of_pos_left hk (sub_pos.mpr (hc.trans_le h₅))
  linarith

end Sweep
end Orchard
