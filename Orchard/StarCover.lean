module

public import Orchard.Components
public import Orchard.Intersection

/-! A local version of the weak cubic cover. At each centre, cover the
points on each spanned ray by a single member of a family of cubics.
The size restriction is only on the sum over all centres. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical

def CoversAt (P : Finset Point) (p : Point) (T : Finset CubicForm) : Prop :=
  ∀ q ∈ P, p ≠ q → ∃ F ∈ T,
    ∀ x ∈ onLine P (joinPair (p,q)), F.eval (liftPt x) = 0

def StarCover (P : Finset Point) : Prop :=
  ∃ T : Point → Finset CubicForm, (∀ p ∈ P, CoversAt P p (T p)) ∧
    ∑ p ∈ P, (T p).card ≤ 2^14 * P.card

variable {P A B : Finset Point} {p q : Point} {T : Finset CubicForm} {D : Conic}

lemma CoversAt.subset (h : CoversAt P p T) : P.erase p ⊆ T.biUnion (onCubic P) := by
  intro q hq
  obtain ⟨ne,hq⟩ := mem_erase.mp hq
  obtain ⟨F,hF,hf⟩ := h q hq ne.symm
  exact mem_biUnion.mpr ⟨F,hF,mem_filter.mpr ⟨hq,hf q
    (mem_onLine.mpr ⟨hq,right_mem_affineSpan_pair _ _ _⟩)⟩⟩

lemma CoversAt.irred_bound (h : CoversAt P p T) (hp : p ∈ P)
    {F : CubicForm} (hF : F.irred) (hn : p ∉ onCubic P F) :
    (onCubic P F).card ≤ 19 * T.card := by
  let f := fun G : CubicForm => if G.eval (liftPt p) = 0 then onCubic (onCubic P F) G else ∅
  have hh : onCubic P F ⊆ T.biUnion f := by
    intro q hq
    have hq' := (mem_filter.mp hq).1
    have ne : p ≠ q := fun e => hn (e.symm ▸ hq)
    obtain ⟨G,hG,hg⟩ := h q hq' ne
    have h₀ := hg p (mem_onLine.mpr ⟨hp,left_mem_affineSpan_pair _ _ _⟩)
    refine mem_biUnion.mpr ⟨G,hG,?_⟩
    rw [show f G = _ from ite_eq_left h₀]
    exact mem_filter.mpr ⟨hq,hg q (mem_onLine.mpr ⟨hq',right_mem_affineSpan_pair _ _ _⟩)⟩
  have hv : ∀ G ∈ T, (f G).card ≤ 19 := by
    intro G _
    unfold f
    split
    · next he => exact cubic_intersection hF (fun e => hn (mem_filter.mpr ⟨hp,e⟩)) he P
    · simp
  exact (card_le_card hh).trans (card_biUnion_le.trans
    ((sum_le_card_nsmul T _ 19 hv).trans (by simp [mul_comm])))

theorem StarCover.large_cubic (h : StarCover P) {F : CubicForm} (hF : F.irred)
    (hm : 2^72 ≤ (onCubic P F).card) : AlmostCubic P (2^75) := by
  obtain ⟨T,ht,hc⟩ := h
  refine ⟨F,hF,?_⟩
  have hv := sum_le_sum (s := P \ onCubic P F) (fun p hp =>
    (ht p (mem_sdiff.mp hp).1).irred_bound (mem_sdiff.mp hp).1 hF (mem_sdiff.mp hp).2)
  rw [sum_const,smul_eq_mul,← mul_sum] at hv
  have hs := sum_le_sum_of_subset (f := fun p => (T p).card)
    (sdiff_subset : P \ onCubic P F ⊆ P)
  have he := card_sdiff_add_card_eq_card (filter_subset (fun x => F.eval (liftPt x) = 0) P)
  change (P \ onCubic P F).card + (onCubic P F).card = P.card at he
  by_contra! hh
  have h₁ := Nat.mul_le_mul_right (P \ onCubic P F).card hm
  have h₂ := Nat.mul_le_mul_right (onCubic P F).card hh.le
  rw [mul_comm (onCubic P F).card] at h₁
  norm_num at hm hc hh h₁ h₂
  omega

def ordinates (P : Finset Point) (p : Point) :=
  P.filter fun q => p ≠ q ∧ joinPair (p,q) ∈ rich P 2

lemma ordinate_sum (P : Finset Point) :
    ∑ p ∈ P, (ordinates P p).card = 2*N P 2 := by
  let S := P.offDiag.filter fun q => joinPair q ∈ rich P 2
  have hh (p) (hp : p ∈ P) : (ordinates P p).card = (S.filter fun a => a.1 = p).card := by
    apply card_bij fun q _ => (p,q)
    · intro q hq
      obtain ⟨hq,ne,h⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hp,hq,ne⟩,h⟩,rfl⟩
    · exact fun _ _ _ _ h => congrArg Prod.snd h
    · rintro ⟨a,b⟩ h
      obtain ⟨hn,he⟩ := mem_filter.mp h
      change a = p at he
      subst a
      obtain ⟨hoff,hl⟩ := mem_filter.mp hn
      obtain ⟨_,hb,ne⟩ := mem_offDiag.mp hoff
      exact ⟨b,mem_filter.mpr ⟨hb,ne,hl⟩,rfl⟩
  rw [sum_congr rfl hh,← card_eq_sum_card_fiberwise
    (show Set.MapsTo Prod.fst (S : Set (Point × Point)) P from
      fun a ha => (mem_offDiag.mp (mem_filter.mp ha).1).1)]
  unfold S
  rw [rich_pairs]
  omega

lemma third_of_not_ordinary (hp : p ∈ P) (hq : q ∈ P) (hne : p ≠ q)
    (hn : q ∉ ordinates P p) : ∃ r ∈ P, r ≠ p ∧ r ≠ q ∧ r ∈ joinPair (p,q) := by
  by_contra! no
  apply hn
  refine mem_filter.mpr ⟨hq,hne,mem_rich.mpr ⟨join_mem hp hq hne,?_⟩⟩
  apply card_eq_two.mpr
  refine ⟨p,q,hne,?_⟩
  ext r
  rw [mem_onLine,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hr,hl⟩
    by_contra! he
    exact no r hr he.1 he.2 hl
  · rintro (rfl|rfl)
    · exact ⟨hp,left_mem_affineSpan_pair _ _ _⟩
    · exact ⟨hq,right_mem_affineSpan_pair _ _ _⟩

def crowded (B : Finset Point) (p : Point) :=
  B.filter fun q => ∃ r ∈ B, r ≠ q ∧ r ∈ joinPair (p,q)

def singleRay (P B : Finset Point) (p : Point) := B \ (crowded B p ∪ ordinates P p)

lemma ray_match (hp : p ∈ P) (hb : B ⊆ P) (hn : p ∉ B) :
    ∃ f : Point → Point, Set.InjOn f (singleRay P B p) ∧
      ∀ q ∈ singleRay P B p, f q ∈ P \ B ∧ f q ≠ p ∧ f q ∈ joinPair (p,q) := by
  have hh : ∀ q ∈ singleRay P B p,
      ∃ r ∈ P \ B, r ≠ p ∧ r ∈ joinPair (p,q) := by
    intro q hq
    obtain ⟨hq,he⟩ := mem_sdiff.mp hq
    have ne : p ≠ q := fun e => hn (e.symm ▸ hq)
    obtain ⟨r,hr,hrp,hrq,h⟩ := third_of_not_ordinary hp (hb hq) ne
      (fun e => he (mem_union_right _ e))
    exact ⟨r,mem_sdiff.mpr ⟨hr,fun h' => he (mem_union_left _
      (mem_filter.mpr ⟨hq,r,h',hrq,h⟩))⟩,hrp,h⟩
  choose! f hf using hh
  refine ⟨f,?_,hf⟩
  intro q hq r hr e
  have he (q) (hq : q ∈ singleRay P B p) : joinPair (p,f q) = joinPair (p,q) := by
    have h' := (mem_sdiff.mp hq).1
    exact join_eq (join_mem hp (hb h') (fun e => hn (e.symm ▸ h')))
      (left_mem_affineSpan_pair _ _ _) (hf _ hq).2.2 (hf _ hq).2.1.symm
  by_contra n
  apply (mem_sdiff.mp hq).2
  refine mem_union_left _ (mem_filter.mpr ⟨(mem_sdiff.mp hq).1,r,
    (mem_sdiff.mp hr).1,Ne.symm n,?_⟩)
  rw [← he _ hq,e,he _ hr]
  exact right_mem_affineSpan_pair _ _ _

end Orchard
