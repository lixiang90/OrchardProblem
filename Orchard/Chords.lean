module

public import Orchard.Plane
public import Orchard.Triples

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Orchard

variable {G : Type} [AddCommGroup G] {A P : Finset Point} {l : Flat}

/-- Labelling the nonsingular real points in the configuration by elements of
an abelian group. The chord condition is only imposed for distinct points. -/
structure Chords (A : Finset Point) (G : Type) [AddCommGroup G] where
  lab : Point → G
  inj : Set.InjOn lab A
  chord : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → z ≠ x → z ≠ y →
    (z ∈ joinPair (x,y) ↔ lab z = third (lab x) (lab y))

lemma third_on_line {x y : Point}
    (h : (onLine A (joinPair (x,y))).card = 3) :
    ∃ z ∈ A, z ≠ x ∧ z ≠ y ∧ z ∈ joinPair (x,y) := by
  by_contra! hn
  have hs : onLine A (joinPair (x,y)) ⊆ ({x,y} : Finset Point) := by
    intro z hz
    obtain ⟨ha,hl⟩ := mem_onLine.mp hz
    by_cases e : z = x
    · simp [e]
    by_cases f : z = y
    · simp [f]
    exact False.elim (hn z ha e f hl)
  have hc := card_le_card hs
  have hm : (insert x ({y} : Finset Point)).card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  omega

namespace Chords

variable (C : Chords A G)

def labels := A.image C.lab
@[simp] lemma size : C.labels.card = A.card := card_image_of_injOn C.inj

lemma label_in {x : Point} (hx : x ∈ A) : C.lab x ∈ C.labels := mem_image_of_mem _ hx

lemma exactly_three {x y z : Point} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hne : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (ht : C.lab z = third (C.lab x) (C.lab y)) :
    (onLine A (joinPair (x,y))).card = 3 := by
  have he : onLine A (joinPair (x,y)) = {x,y,z} := by
    ext w
    rw [mem_onLine, mem_insert, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hw,hl⟩
      by_cases he : w = x
      · exact Or.inl he
      by_cases hf : w = y
      · exact Or.inr (Or.inl hf)
      exact Or.inr (Or.inr (C.inj hw hz
        (((C.chord x hx y hy w hw hne he hf).mp hl).trans ht.symm)))
    · rintro (rfl | rfl | rfl)
      · exact ⟨hx, left_mem_affineSpan_pair _ _ _⟩
      · exact ⟨hy, right_mem_affineSpan_pair _ _ _⟩
      · exact ⟨hz, (C.chord _ hx _ hy _ hz hne hzx hzy).mpr ht⟩
  exact card_eq_three.mpr ⟨x,y,z,hne,hzx.symm,hzy.symm,he⟩

/-- Each geometric triple line contributes exactly six ordered pairs. -/
theorem count : (valid C.labels).card = 6 * N A 3 := by
  have eq : (A.offDiag.filter fun p => joinPair p ∈ rich A 3).card = (valid C.labels).card := by
    apply card_bij (fun p _ => (C.lab p.1, C.lab p.2))
    · rintro ⟨x,y⟩ h
      obtain ⟨hp,hl⟩ := mem_filter.mp h
      obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hp
      obtain ⟨z,hz,hzx,hzy,hlz⟩ := third_on_line (mem_rich.mp hl).2
      have he := (C.chord _ hx _ hy _ hz hne hzx hzy).mp hlz
      refine mem_filter.mpr ⟨mem_product.mpr ⟨C.label_in hx, C.label_in hy⟩, ?_⟩
      dsimp only at *
      rw [← he]
      exact ⟨C.label_in hz, fun h => hne (C.inj hx hy h),
        fun h => hzx (C.inj hz hx h),fun h => hzy (C.inj hz hy h)⟩
    · intro p hp q hq e
      obtain ⟨hx,hy,_⟩ := mem_offDiag.mp (mem_filter.mp hp).1
      obtain ⟨ha,hb,_⟩ := mem_offDiag.mp (mem_filter.mp hq).1
      exact Prod.ext (C.inj hx ha (congrArg Prod.fst e)) (C.inj hy hb (congrArg Prod.snd e))
    · rintro ⟨a,b⟩ h
      obtain ⟨hp,ht,hne,hx,hy⟩ := mem_filter.mp h
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      dsimp only at *
      obtain ⟨x,hx',rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy',rfl⟩ := mem_image.mp hb
      obtain ⟨z,hz,he⟩ := mem_image.mp ht
      have nxy : x ≠ y := fun e => hne (congrArg C.lab e)
      have nzx : z ≠ x := fun e => hx (he.symm.trans (congrArg C.lab e))
      have nzy : z ≠ y := fun e => hy (he.symm.trans (congrArg C.lab e))
      exact ⟨(x,y), mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx',hy',nxy⟩,
        mem_rich.mpr ⟨join_mem hx' hy' nxy,
          C.exactly_three hx' hy' hz nxy nzx nzy he⟩⟩, rfl⟩
  rw [← eq, rich_pairs]
  omega

/-- An unconditional consequence of the chord law and the two torsion counts. -/
theorem bound (h : TorsionBounds C.labels) (hm : 48 ≤ A.card) :
    12 * N A 3 + (errors C.labels).card + 6 * A.card ≤ 2 * (A.card * A.card) + 12 := by
  have hb := valid_bound C.labels h (by simpa using hm)
  rw [C.count, C.size] at hb
  omega

end Chords
end Orchard
