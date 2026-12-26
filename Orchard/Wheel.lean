module

public import Orchard.Polygon

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Orchard.Wheel

variable {m : ℕ} [NeZero m] {X : Finset Point} (W : Wheel X m)

def side (i j : ZMod m) := joinPair (W.V i,W.D j)
def tan (i : ZMod m) := W.side i (i+i)
def axis (i j : ZMod m) := joinPair (W.D i,W.D j)

lemma vmem (i : ZMod m) : W.V i ∈ X := (W.cover _).mpr (Or.inl ⟨i,rfl⟩)
lemma dmem (i : ZMod m) : W.D i ∈ X := (W.cover _).mpr (Or.inr ⟨i,rfl⟩)
lemma smem (i j : ZMod m) : W.side i j ∈ spanned X :=
  join_mem (W.vmem i) (W.dmem j) (W.sep i j)

lemma vert_side (i j k : ZMod m) : W.V k ∈ W.side i j ↔ k = i ∨ i+k = j := by
  by_cases e : i = k
  · subst k
    exact iff_of_true (left_mem_affineSpan_pair _ _ _) (Or.inl rfl)
  rw [side,map_spans _ (W.vert i) (W.dir j) (W.vert k),chord_span _ _ _ e]
  simp [Ne.symm e]

lemma dir_axis {i j : ZMod m} (ne : i ≠ j) (k : ZMod m) :
    W.D k ∈ W.axis i j := by
  rw [axis,map_spans _ (W.dir i) (W.dir j) (W.dir k),dir_span ne]
  rfl

lemma not_axis {i j : ZMod m} (ne : i ≠ j) (k : ZMod m) :
    W.V k ∉ W.axis i j := by
  rw [axis,map_spans _ (W.dir i) (W.dir j) (W.vert k),dir_span ne]
  exact one_ne_zero

lemma dir_side (i j k : ZMod m) : W.D k ∈ W.side i j ↔ k = j := by
  constructor
  · intro h
    by_contra ne
    have e : W.axis k j = W.side i j := join_eq (W.smem i j) h
      (right_mem_affineSpan_pair _ _ _) (fun e => ne (W.di e))
    exact W.not_axis ne i (by rw [e]; exact left_mem_affineSpan_pair _ _ _)
  · rintro rfl
    exact right_mem_affineSpan_pair _ _ _

lemma vv {i j : ZMod m} (ne : i ≠ j) :
    joinPair (W.V i, W.V j) = W.side i (i+j) :=
  join_eq (W.smem _ _) (left_mem_affineSpan_pair _ _ _)
    ((W.vert_side _ _ _).mpr (Or.inr rfl)) (fun e => ne (W.vi e))

lemma side_set (i j : ZMod m) :
    onLine X (W.side i j) = {W.V i,W.D j,W.V (j-i)} := by
  ext x
  simp only [mem_onLine,mem_insert,mem_singleton]
  constructor
  · rintro ⟨h,hl⟩
    rcases (W.cover x).mp h with ⟨k,rfl⟩|⟨k,rfl⟩
    · rcases (W.vert_side _ _ _).mp hl with h|h
      · exact Or.inl (congrArg _ h)
      · subst j
        exact Or.inr (Or.inr (congrArg _ (by abel)))
    · exact Or.inr (Or.inl (congrArg _ ((W.dir_side _ _ _).mp hl)))
  · rintro (rfl|rfl|rfl)
    · exact ⟨W.vmem _,left_mem_affineSpan_pair _ _ _⟩
    · exact ⟨W.dmem _,right_mem_affineSpan_pair _ _ _⟩
    · exact ⟨W.vmem _,(W.vert_side _ _ _).mpr (Or.inr (by abel))⟩

lemma tangent_set (i : ZMod m) : onLine X (W.tan i) = {W.V i,W.D (i+i)} := by
  rw [tan,W.side_set,add_sub_cancel_left]
  ext x
  simp only [mem_insert,mem_singleton]
  tauto

lemma tangent_rich (i : ZMod m) : W.tan i ∈ rich X 2 :=
  mem_rich.mpr ⟨W.smem _ _,card_eq_two.mpr ⟨_,_,W.sep _ _,W.tangent_set _⟩⟩

lemma side_rich {i j : ZMod m} (ne : j ≠ i+i) : W.side i j ∈ rich X 3 := by
  apply mem_rich.mpr
  have h : i ≠ j-i := fun e => ne (eq_sub_iff_add_eq.mp e).symm
  exact ⟨W.smem i j,card_eq_three.mpr ⟨_,_,_,W.sep _ _,fun e => h (W.vi e),
    (W.sep _ _).symm,W.side_set i j⟩⟩

lemma tangent_inj : Function.Injective W.tan := by
  intro i j h
  have h' : W.V i ∈ W.side j (j+j) := by
    change W.V i ∈ W.tan j
    rw [← h]; exact left_mem_affineSpan_pair _ _ _
  rcases (W.vert_side _ _ _).mp h' with e|e
  · exact e
  · exact add_left_cancel e

lemma types {l : Flat} (hl : l ∈ spanned X) :
    (∃ i j, l = W.side i j) ∨ (∃ i j, i ≠ j ∧ l = W.axis i j) := by
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hl
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hp
  dsimp only at *
  rcases (W.cover _).mp hx with ⟨i,rfl⟩|⟨i,rfl⟩ <;>
    rcases (W.cover _).mp hy with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact Or.inl ⟨i,i+j,W.vv (fun e => ne (congrArg _ e))⟩
  · exact Or.inl ⟨i,j,rfl⟩
  · exact Or.inl ⟨j,i,AffineSubspace.affineSpan_pair_comm⟩
  · exact Or.inr ⟨i,j,fun e => ne (congrArg _ e),rfl⟩

lemma ordinary (hm : 4 ≤ m) : rich X 2 = univ.image W.tan := by
  ext l
  constructor
  · intro hl
    obtain ⟨hs,hc⟩ := mem_rich.mp hl
    rcases W.types hs with ⟨i,j,rfl⟩|⟨i,j,ne,rfl⟩
    · by_cases e : j = i+i
      · subst j
        exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
      have ht := (mem_rich.mp (W.side_rich e)).2
      omega
    · have h : (univ.image W.D) ⊆ onLine X (W.axis i j) := by
        intro x hx
        obtain ⟨k,_,rfl⟩ := mem_image.mp hx
        exact mem_onLine.mpr ⟨W.dmem _,W.dir_axis ne k⟩
      have h' := card_le_card h
      rw [card_image_of_injective _ W.di,card_univ,ZMod.card,hc] at h'
      omega
  · intro hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact W.tangent_rich i

include W in
lemma rays_bound (p : Point) (hp : p ∉ X) : m ≤ (rays X p).card := by
  have ne : ∀ x ∈ X, p ≠ x := fun x h e => hp (e.symm ▸ h)
  have aux : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → joinPair (p,x) = joinPair (p,y) →
      p ∈ joinPair (x,y) := by
    intro x hx y hy h e
    have hs := join_mem (mem_insert_self p X) (mem_insert_of_mem hx) (ne _ hx)
    rw [join_eq hs (right_mem_affineSpan_pair _ _ _)
      (show y ∈ joinPair (p,x) by rw [e]; exact right_mem_affineSpan_pair _ _ _) h]
    exact left_mem_affineSpan_pair _ _ _
  have hc : ∀ f : ZMod m → Point, (∀ i, f i ∈ X) →
      Function.Injective (fun i => joinPair (p,f i)) → m ≤ (rays X p).card := by
    intro f hf hi
    have h := card_le_card_of_injOn (fun i => joinPair (p,f i))
      (s := univ) (t := rays X p) (fun i _ => mem_image_of_mem _ (hf i)) hi.injOn
    rwa [card_univ,ZMod.card] at h
  by_cases h : ∃ i j, i ≠ j ∧ p ∈ W.axis i j
  · obtain ⟨i,j,ne',he⟩ := h
    apply hc W.V W.vmem
    intro k l eq
    by_contra hn
    have hl := aux _ (W.vmem k) _ (W.vmem l) (fun e => hn (W.vi e)) eq
    rw [W.vv hn] at hl
    have h₁ := join_eq (W.smem k (k+l)) hl (right_mem_affineSpan_pair _ _ _)
      (ne _ (W.dmem _))
    have h₂ := join_eq (join_mem (W.dmem i) (W.dmem j) (fun e => ne' (W.di e)))
      he (W.dir_axis ne' (k+l)) (ne _ (W.dmem _))
    have hh : W.axis i j = W.side k (k+l) := h₂.symm.trans h₁
    exact W.not_axis ne' k (by rw [hh]; exact left_mem_affineSpan_pair _ _ _)
  · apply hc W.D W.dmem
    intro i j eq
    by_contra hn
    exact h ⟨i,j,hn,aux _ (W.dmem i) _ (W.dmem j) (fun e => hn (W.di e)) eq⟩

end Orchard.Wheel
