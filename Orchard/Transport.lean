module

public import Orchard.Polar

/-! Projective invariance of the counts of lines with exactly k points. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Orchard

lemma map_spans {x y z : Point} {u v w : Hom} (M : Hom ≃ₗ[ℝ] Hom)
    (hx : samePoint (M (liftPt x)) u) (hy : samePoint (M (liftPt y)) v)
    (hz : samePoint (M (liftPt z)) w) :
    z ∈ joinPair (x,y) ↔ spans u v w := by
  obtain ⟨a,ha,ea⟩ := hx
  obtain ⟨b,hb,eb⟩ := hy
  obtain ⟨c,hc,ec⟩ := hz
  rw [mem_iff_spans, ← spans_scale (u := u) (v := v) (w := w) ha hb hc, ← ea,← eb,← ec]
  unfold spans
  simp only [← map_smul, ← map_add,M.injective.eq_iff]

namespace View

variable {P Q : Finset Point} (v : View P Q) {x y z : Point}
include v

lemma mem (hx : x ∈ P) : v.f x ∈ Q := by
  have hh := mem_image_of_mem v.f hx
  rw [v.image] at hh
  exact hh

lemma preimage (hx : x ∈ Q) : ∃ t ∈ P, v.f t = x :=
  mem_image.mp (v.image.symm ▸ hx : x ∈ P.image v.f)

lemma line_size (hx : x ∈ P) (hy : y ∈ P) :
    (onLine Q (joinPair (v.f x,v.f y))).card = (onLine P (joinPair (x,y))).card := by
  have hh : ∀ z ∈ P, z ∈ joinPair (x,y) ↔ v.f z ∈ joinPair (v.f x,v.f y) := by
    intro z hz
    rw [map_spans v.M (v.change _ hx) (v.change _ hy) (v.change _ hz),mem_iff_spans]
  symm
  apply card_bij (fun z _ => v.f z)
  · intro z hz
    obtain ⟨hz,hl⟩ := mem_onLine.mp hz
    exact mem_onLine.mpr ⟨v.mem hz,(hh _ hz).mp hl⟩
  · exact fun _ h _ h' e => v.inj (mem_onLine.mp h).1 (mem_onLine.mp h').1 e
  · intro z hz
    obtain ⟨hz,hl⟩ := mem_onLine.mp hz
    obtain ⟨w,hw,rfl⟩ := v.preimage hz
    exact ⟨w,mem_onLine.mpr ⟨hw,(hh _ hw).mpr hl⟩,rfl⟩

theorem count (k : ℕ) (hk : 2 ≤ k) : N Q k = N P k := by
  have hh : 0 < k*k-k := by
    have := Nat.mul_le_mul_right k hk
    omega
  symm
  apply Nat.eq_of_mul_eq_mul_right hh
  rw [← rich_pairs, ← rich_pairs]
  apply card_bij (fun p _ => (v.f p.1,v.f p.2))
  · rintro ⟨x,y⟩ h
    obtain ⟨h,hl⟩ := mem_filter.mp h
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp h
    have n : v.f x ≠ v.f y := fun e => ne (v.inj hx hy e)
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨v.mem hx,v.mem hy,n⟩,
      mem_rich.mpr ⟨join_mem (v.mem hx) (v.mem hy) n,
        (v.line_size hx hy).trans (mem_rich.mp hl).2⟩⟩
  · intro a ha b hb he
    obtain ⟨ha,ha',_⟩ := mem_offDiag.mp (mem_filter.mp ha).1
    obtain ⟨hb,hb',_⟩ := mem_offDiag.mp (mem_filter.mp hb).1
    exact Prod.ext (v.inj ha hb (congrArg Prod.fst he)) (v.inj ha' hb' (congrArg Prod.snd he))
  · rintro ⟨x,y⟩ h
    obtain ⟨h,hl⟩ := mem_filter.mp h
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp h
    obtain ⟨a,ha,rfl⟩ := v.preimage hx
    obtain ⟨b,hb,rfl⟩ := v.preimage hy
    have n : a ≠ b := fun e => ne (congrArg v.f e)
    exact ⟨(a,b),mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha,hb,n⟩,mem_rich.mpr
      ⟨join_mem ha hb n,(v.line_size ha hb).symm.trans (mem_rich.mp hl).2⟩⟩,rfl⟩

lemma ordinary : N Q 2 = N P 2 := v.count _ le_rfl

lemma nc (h : noncollinear P) : noncollinear Q := by
  refine ⟨v.size.symm ▸ h.1,?_⟩
  intro l hl
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hl
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hxy
  obtain ⟨a,ha,rfl⟩ := v.preimage hx
  obtain ⟨b,hb,rfl⟩ := v.preimage hy
  rw [v.line_size ha hb,v.size]
  exact h.2 _ (join_mem ha hb (fun e => ne (congrArg v.f e)))

end View
end Orchard
