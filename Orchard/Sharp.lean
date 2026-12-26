module

public import Orchard.CubicParam
public import Orchard.Threshold

@[expose] public section
noncomputable section
open Real Finset
open scoped Classical
namespace Orchard

variable {G : Type} [AddCommGroup G] {A : Finset Point}

namespace Chords
variable (C : Chords A G)
include C

lemma two_or_three {l : Flat} (hl : l ∈ spanned A) :
    (onLine A l).card = 2 ∨ (onLine A l).card = 3 := by
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hl
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp h
  dsimp only at *
  by_cases h : ∃ z ∈ A, z ≠ x ∧ z ≠ y ∧ z ∈ joinPair (x,y)
  · obtain ⟨z,hz,hzx,hzy,hlz⟩ := h
    exact Or.inr (C.exactly_three hx hy hz ne hzx hzy
      ((C.chord _ hx _ hy _ hz ne hzx hzy).mp hlz))
  left
  apply card_eq_two.mpr
  refine ⟨x,y,ne,?_⟩
  ext z
  rw [mem_onLine,mem_insert,mem_singleton]
  constructor
  · intro hz
    by_contra! he
    exact h ⟨z,hz.1,he.1,he.2,hz.2⟩
  · rintro (rfl|rfl)
    · exact ⟨hx,left_mem_affineSpan_pair _ _ _⟩
    · exact ⟨hy,right_mem_affineSpan_pair _ _ _⟩

lemma all_pairs :
    2 * N A 2 + 6 * N A 3 + A.card = A.card * A.card := by
  have hu : rich A 2 ∪ rich A 3 = spanned A := by
    apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    intro l hl
    rcases C.two_or_three hl with h|h
    · exact mem_union_left _ (mem_rich.mpr ⟨hl,h⟩)
    · exact mem_union_right _ (mem_rich.mpr ⟨hl,h⟩)
  have hd : Disjoint (rich A 2) (rich A 3) := by
    rw [disjoint_left]
    intro l ha hb
    exact (by decide : (2 : ℕ) ≠ 3) ((mem_rich.mp ha).2.symm.trans (mem_rich.mp hb).2)
  have H := pair_count A
  rw [← hu, sum_union hd, rich_sum, rich_sum] at H
  have h0 : A.card ≤ A.card * A.card := by nlinarith
  omega

/-- Counts for *any* finite closed set of group labels, including cosets.
Keeping the number of flexes avoids the shifted-coset error in v3, p. 19. -/
theorem closed_counts (hc : ∀ x ∈ C.labels, ∀ y ∈ C.labels, third x y ∈ C.labels) :
    N A 2 + (flex C.labels).card = A.card ∧
    6 * N A 3 + 3 * A.card = A.card * A.card + 2 * (flex C.labels).card := by
  have he : errors C.labels = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p h
    obtain ⟨hp,hn⟩ := mem_filter.mp h
    exact hn (hc _ (mem_product.mp hp).1 _ (mem_product.mp hp).2)
  have hg : gaps C.labels = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p h
    obtain ⟨hp,hn⟩ := mem_filter.mp h
    exact hn (hc _ hp _ hp)
  have ht := triple_identity C.labels
  rw [C.count, he, hg, card_empty,card_empty,C.size] at ht
  have ha := C.all_pairs
  omega

theorem closed_sharp (hc : ∀ x ∈ C.labels, ∀ y ∈ C.labels, third x y ∈ C.labels)
    (hf : 1 ≤ (flex C.labels).card) (hf' : (flex C.labels).card ≤ 3) (hn : 3 ≤ A.card) :
    N A 3 = orchardNumber A.card ∧
    N A 2 = A.card - 1 - 2 * (if 3 ∣ A.card then 1 else 0) := by
  obtain ⟨h₂,h₃⟩ := C.closed_counts hc
  have he : A.card * (A.card - 3) + 3 * A.card = A.card * A.card := by
    rw [mul_comm 3, ← mul_add, Nat.sub_add_cancel hn]
  constructor
  · unfold orchardNumber
    omega
  · have hmod := Nat.mul_mod A.card A.card 3
    have hcases : A.card % 3 = 0 ∨ A.card % 3 = 1 ∨ A.card % 3 = 2 := by omega
    rcases hcases with h|h|h <;> rw [h] at hmod <;> simp only [Nat.dvd_iff_mod_eq_zero,h] <;> norm_num <;> omega

end Chords

namespace Param

/-- The cyclic parameters give an affine set with exactly the cyclic chord law. -/
theorem cyclic (n : ℕ) [NeZero n] :
    ∃ A : Finset Point, ∃ C : Chords A (ZMod n), A.card = n ∧ C.labels = univ := by
  obtain ⟨r,hr⟩ := chart n
  let f : ZMod n → Point := fun i => pt r (angle i)
  have hf : Function.Injective f := by
    intro i j he
    by_contra hn
    exact angle_ne hn (separate r _ _ (hr i) (hr j) he)
  let g := Function.invFun f
  have hg : ∀ a, g (f a) = a := Function.leftInverse_invFun hf
  let A := univ.image f
  have hga : Set.InjOn g A := by
    intro x hx y hy h
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    rw [hg,hg] at h
    rw [h]
  have chord : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → z ≠ x → z ≠ y →
      (z ∈ joinPair (x,y) ↔ g z = third (g x) (g y)) := by
    intro x hx y hy z hz hxy hzx hzy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    obtain ⟨c,_,rfl⟩ := mem_image.mp hz
    have ab : a ≠ b := fun e => hxy (congrArg f e)
    have ac : a ≠ c := fun e => hzx (congrArg f e.symm)
    have bc : b ≠ c := fun e => hzy (congrArg f e.symm)
    rw [mem_iff_area hxy,hg,hg,hg]
    unfold f
    rw [det _ _ _ _ (hr a) (hr b) (hr c), div_eq_zero_iff]
    simp only [mul_eq_zero,angle_ne ab,angle_ne ac,angle_ne bc, hr, false_or,or_false,angle_sum]
  refine ⟨A, ⟨g,hga,chord⟩, ?_, ?_⟩
  · rw [show A = univ.image f from rfl,card_image_of_injective _ hf,card_univ,ZMod.card]
  · ext i
    simp only [Chords.labels, A, mem_image, mem_univ, iff_true]
    exact ⟨f i, ⟨i,trivial,rfl⟩, hg i⟩

private lemma zero_flex (G : Type) [AddCommGroup G] [Fintype G] :
    (0 : G) ∈ flex univ := mem_filter.mpr ⟨mem_univ _, by simp [third]⟩

theorem cyclic_flex (n : ℕ) [NeZero n] :
    1 ≤ (flex (univ : Finset (ZMod n))).card ∧
    (flex (univ : Finset (ZMod n))).card ≤ 3 := by
  constructor
  · apply card_pos.mpr
    exact ⟨_, zero_flex (ZMod n)⟩
  let S := flex (univ : Finset (ZMod n))
  let u := fun x : ZMod n => 3 * x.val / n
  have hn : 0 < n := NeZero.pos n
  have eq : ∀ x ∈ S, n * u x = 3 * x.val := by
    intro x hx
    simp only [S,flex,mem_filter,mem_univ,true_and] at hx
    have h : third x x = x := hx
    have hd : n ∣ 3 * x.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat]
      unfold third at h
      linear_combination -h
    exact Nat.mul_div_cancel' hd
  have h : S.card ≤ (range 3).card := by
    apply card_le_card_of_injOn u
    · intro x hx
      apply mem_range.mpr
      apply Nat.lt_of_mul_lt_mul_left (a := n)
      rw [eq x hx]
      have h := x.val_lt
      omega
    · intro x hx y hy hxy
      apply ZMod.val_injective n
      have e := eq x hx
      rw [hxy, eq y hy] at e
      omega
  rwa [card_range] at h

end Param

/-- Sharpness for every n ≥ 3. This theorem requires no structural hypothesis. -/
theorem attain (n : ℕ) (hn : 3 ≤ n) :
    ∃ P : Finset Point, P.card = n ∧ N P 3 = orchardNumber n ∧
      N P 2 = n - 1 - 2 * (if 3 ∣ n then 1 else 0) := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨A,C,hA,hC⟩ := Param.cyclic n
  obtain ⟨ha,hb⟩ := Param.cyclic_flex n
  rw [← hC] at ha hb
  have h := C.closed_sharp (by simp [hC]) ha hb (by omega)
  rw [hA] at h
  exact ⟨A,hA,h⟩

end Orchard
