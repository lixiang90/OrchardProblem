module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! A counting lemma for a finite subset of an abelian group.
It replaces the qualitative stability argument of §7 for the orchard bound. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Orchard

variable {G : Type*} [AddCommGroup G]

def third (x y : G) : G := -x - y

lemma third_inj (x : G) : Function.Injective (third x) :=
  fun _ _ h => sub_right_inj.mp h

def errors (A : Finset G) := (A ×ˢ A).filter fun p => third p.1 p.2 ∉ A

def loss (A : Finset G) (f : G → G) := (A.filter (fun a => f a ∉ A)).card
def hits (A : Finset G) (x : G) := (A.filter (fun a => third x a ∈ A)).card

lemma hits_add_loss (A : Finset G) (x : G) : hits A x + loss A (third x) = A.card :=
  card_filter_add_card_filter_not (fun a => third x a ∈ A)

lemma sum_loss (A : Finset G) : ∑ a ∈ A, loss A (third a) = (errors A).card := by
  simp only [errors, loss, card_filter, sum_product]

omit [AddCommGroup G] in
lemma loss_comp (A : Finset G) (f g : G → G) (hf : Function.Injective f) :
    loss A (g ∘ f) ≤ loss A f + loss A g := by
  let T := A.filter fun a => (g ∘ f) a ∉ A
  have h₁ : (T.filter fun a => f a ∈ A).card ≤ loss A g := by
    apply card_le_card_of_injOn f _ hf.injOn
    intro a ha
    obtain ⟨ht, hfa⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hfa, (mem_filter.mp ht).2⟩
  have h₂ : (T.filter fun a => f a ∉ A).card ≤ loss A f := by
    apply card_le_card
    intro a ha
    obtain ⟨ht, hfa⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1, hfa⟩
  change T.card ≤ _
  have h := card_filter_add_card_filter_not (s := T) (fun a => f a ∈ A)
  omega

/-- Three reflections give another reflection. -/
lemma loss_three (A : Finset G) (x y u : G) :
    loss A (third (third x y)) ≤
      loss A (third u) + loss A (third y) + loss A (third (third x u)) := by
  have e : third (third x y) = third (third x u) ∘ (third y ∘ third u) := by
    funext a
    simp only [Function.comp_apply, third]
    abel
  rw [e]
  exact (loss_comp _ _ _ ((third_inj y).comp (third_inj u))).trans
    (Nat.add_le_add_right (loss_comp _ _ _ (third_inj u)) _)

lemma loss_pair (A : Finset G) (x y : G) :
    A.card * loss A (third (third x y)) ≤
      A.card * (loss A (third x) + loss A (third y)) + 2 * (errors A).card := by
  let S := A.filter fun a => third x a ∈ A
  have hu : ∑ u ∈ S, loss A (third u) ≤ (errors A).card := by
    rw [← sum_loss]
    exact sum_le_sum_of_subset (filter_subset _ _)
  have hv : ∑ u ∈ S, loss A (third (third x u)) ≤ (errors A).card := by
    rw [← sum_loss]
    apply sum_le_sum_of_injOn (third x) (third_inj x).injOn
    · exact image_subset_iff.mpr fun _ h => (mem_filter.mp h).2
    · intros; exact le_rfl
    · intros; exact Nat.zero_le _
  have hh := sum_le_sum (s := S) (fun u _ => loss_three A x y u)
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hh
  have hl : loss A (third (third x y)) ≤ A.card := card_filter_le _ _
  have hs : S.card + loss A (third x) = A.card := hits_add_loss A x
  have hm := Nat.mul_le_mul_left (loss A (third x)) hl
  have hn := Nat.mul_le_mul_right (loss A (third y)) (show S.card ≤ A.card by omega)
  nlinarith only [hu, hv, hh, hm, hn, congrArg (· * loss A (third (third x y))) hs]

lemma hits_fiber (A : Finset G) (t : G) (ht : t ∉ A) :
    hits A t = ((errors A).filter fun p => third p.1 p.2 = t).card := by
  apply card_bij (fun a _ => (a, third t a))
  · intro a ha
    obtain ⟨ha, h⟩ := mem_filter.mp ha
    have he : third a (third t a) = t := by unfold third; abel
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha, h⟩, fun h => ht (he ▸ (show third a (third t a) ∈ A from h))⟩, he⟩
  · intro a _ b _ h
    exact congrArg Prod.fst h
  · rintro ⟨a,b⟩ hp
    obtain ⟨h, rfl⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp h).1
    have e : third (third a b) a = b := by unfold third; abel
    exact ⟨a, mem_filter.mpr ⟨ha, e.symm ▸ hb⟩, Prod.ext rfl e⟩

variable {ι : Type*}

lemma sum_hits_le (A : Finset G) (S : Finset ι) (z : ι → G) (k : ℕ)
    (hz : ∀ i ∈ S, z i ∉ A)
    (hk : ∀ t, (S.filter fun i => z i = t).card ≤ k) :
    ∑ i ∈ S, hits A (z i) ≤ k * (errors A).card := by
  let T := S.image z
  have h : Set.MapsTo z (S : Set ι) (T : Set G) := fun _ hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to (g := z) (t := T) (fun i hi => h hi)]
  calc
    _ ≤ ∑ t ∈ T, k * ((errors A).filter fun p => third p.1 p.2 = t).card := by
      apply sum_le_sum
      intro t ht
      obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
      rw [sum_const_nat (m := hits A (z j)) (fun i hi => congrArg (hits A) (mem_filter.mp hi).2)]
      rw [hits_fiber A _ (hz j hj)]
      exact Nat.mul_le_mul_right _ (hk _)
    _ ≤ _ := by
      rw [← mul_sum, sum_card_fiberwise_eq_card_filter (errors A) T
        (fun p => third p.1 p.2)]
      exact Nat.mul_le_mul_left _ (card_filter_le _ _)

lemma sum_loss_le (A : Finset G) (S : Finset ι) (x : ι → G)
    (hx : Set.InjOn x S) (hx' : ∀ i ∈ S, x i ∈ A) :
    ∑ i ∈ S, loss A (third (x i)) ≤ (errors A).card := by
  rw [← sum_loss]
  apply sum_le_sum_of_injOn x hx (image_subset_iff.mpr hx')
  · intros; exact le_rfl
  · intros; exact Nat.zero_le _

/-- A matching of missing chords with multiplicity at most k among third points.
The estimate works without any near-subgroup hypothesis. -/
theorem missing_matching (A : Finset G) (S : Finset ι) (x y : ι → G) (k : ℕ)
    (hx : Set.InjOn x S) (hy : Set.InjOn y S)
    (hx' : ∀ i ∈ S, x i ∈ A) (hy' : ∀ i ∈ S, y i ∈ A)
    (hz : ∀ i ∈ S, third (x i) (y i) ∉ A)
    (hk : ∀ t, (S.filter fun i => third (x i) (y i) = t).card ≤ k) :
    A.card * S.card ≤ (k + 4) * (errors A).card := by
  have hc := card_le_card_of_injOn x (show Set.MapsTo x S A from fun i hi => hx' i hi) hx
  by_cases h0 : A.card = 0
  · simp [h0]
  have h := sum_le_sum (s := S) (fun i _ => loss_pair A (x i) (y i))
  simp only [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at h
  have he := sum_congr (s₁ := S) (s₂ := S) rfl
    (fun i _ => hits_add_loss A (third (x i) (y i)))
  rw [sum_add_distrib, sum_const, smul_eq_mul] at he
  have hu := sum_hits_le A S (fun i => third (x i) (y i)) k hz hk
  have hv := Nat.add_le_add (sum_loss_le A S x hx hx') (sum_loss_le A S y hy hy')
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero h0)
  nlinarith only [h, congrArg (A.card * ·) he, Nat.mul_le_mul_left A.card hu,
    Nat.mul_le_mul_left A.card hv, Nat.mul_le_mul_right (2 * (errors A).card) hc]

end Orchard
