module

public import Orchard.CubicParam
public import Mathlib.Data.Finset.Max

/-! An independent, metric proof of the Sylvester–Gallai theorem.
Minimize squared altitude over the noncollinear ordered triples. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Orchard
namespace Altitude
def d (a b : Point) := (b.1-a.1)^2 + (b.2-a.2)^2
def h (a b p : Point) := (area a b p)^2 / d a b
def proj (a b p x : Point) := (b.1-a.1)*(x.1-p.1) + (b.2-a.2)*(x.2-p.2)

lemma pos {a b : Point} (hn : a ≠ b) : 0 < d a b := by
  have hd : b.1-a.1 ≠ 0 ∨ b.2-a.2 ≠ 0 := by
    by_contra! he
    exact hn (Prod.ext (sub_eq_zero.mp he.1).symm (sub_eq_zero.mp he.2).symm)
  unfold d
  rcases hd with he | he <;> positivity

lemma along {a b p x y : Point}
    (hx : x ∈ joinPair (a,b)) (hy : y ∈ joinPair (a,b)) :
    area x p y ^ 2 * d a b = area a b p ^ 2 * d x y ∧
    (proj a b p x - proj a b p y)^2 = d a b * d x y ∧
    proj a b p x ^ 2 + area a b p ^ 2 = d a b * d x p := by
  obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
  have e : area (AffineMap.lineMap a b s) p (AffineMap.lineMap a b t) =
      (s-t) * area a b p := by
    simp only [area, AffineMap.lineMap_apply_module',Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub, smul_eq_mul]
    ring
  have f : d (AffineMap.lineMap a b s) (AffineMap.lineMap a b t) = (s-t)^2 * d a b := by
    simp only [d, AffineMap.lineMap_apply_module',Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub, smul_eq_mul]
    ring
  have g : proj a b p (AffineMap.lineMap a b s) - proj a b p (AffineMap.lineMap a b t)
      = (s-t) * d a b := by
    simp only [d,proj, AffineMap.lineMap_apply_module',Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub, smul_eq_mul]
    ring
  rw [e,f,g]
  refine ⟨by ring,by ring,?_⟩
  simp only [area,d,proj, AffineMap.lineMap_apply_module',Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub, smul_eq_mul]
  ring

def triangles (P : Finset Point) :=
  (P ×ˢ P ×ˢ P).filter fun t => area t.1 t.2.1 t.2.2 ≠ 0

lemma exists_triangle {P : Finset Point} (hn : noncollinear P) : (triangles P).Nonempty := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < P.card by have := hn.1; omega)
  have hc := hn.2 _ (join_mem ha hb ne)
  have he : ∃ p ∈ P, p ∉ joinPair (a,b) := by
    by_contra! hh
    have hs : P ⊆ onLine P (joinPair (a,b)) := fun p hp => mem_onLine.mpr ⟨hp,hh p hp⟩
    exact hc.not_ge (card_le_card hs)
  obtain ⟨p,hp,hpl⟩ := he
  exact ⟨(a,b,p),mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,hp⟩⟩,
    mt (mem_iff_area ne).mpr hpl⟩⟩

lemma projection_lt {P : Finset Point} {a b p : Point}
    (hp : p ∈ P) (hn : area a b p ≠ 0)
    (hm : ∀ t ∈ triangles P, h a b p ≤ h t.1 t.2.1 t.2.2)
    {x y : Point} (hx : x ∈ onLine P (joinPair (a,b)))
    (hy : y ∈ onLine P (joinPair (a,b))) (hne : x ≠ y) :
    proj a b p x ^ 2 < (proj a b p x - proj a b p y)^2 := by
  obtain ⟨hx,hxl⟩ := mem_onLine.mp hx
  obtain ⟨hy,hyl⟩ := mem_onLine.mp hy
  have hab : a ≠ b := by rintro rfl; simp [area] at hn
  have hxne : x ≠ p := by rintro rfl; exact hn ((mem_iff_area hab).mp hxl)
  have hb := pos hab
  have hc := pos hxne
  have hd := sq_pos_of_ne_zero hn
  obtain ⟨e,f,g⟩ := along (p := p) hxl hyl
  have he : area x p y ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : 2 ≠ 0),zero_mul] at e
    exact (mul_pos hd (pos hne)).ne e
  have H : h a b p ≤ h x p y :=
    hm (x,p,y) (mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_product.mpr ⟨hp,hy⟩⟩,he⟩)
  rw [h,h, div_le_div_iff₀ hb hc,e] at H
  have H' := le_of_mul_le_mul_left H hd
  rw [f]
  exact lt_of_lt_of_le (by linarith only [g,hd] : proj a b p x ^ 2 < d a b * d x p)
    (mul_le_mul_of_nonneg_left H' hb.le)

lemma opposite {u v : ℝ} (a : u^2 < (u-v)^2) (b : v^2 < (v-u)^2) :
    (u < 0 ∧ 0 < v) ∨ (v < 0 ∧ 0 < u) := by
  have h1 : 0 ≤ u → 0 ≤ v → False := by
    intro hu hv
    rcases le_total u v with h|h
    · nlinarith only [b, mul_nonneg hu (sub_nonneg.mpr h),sq_nonneg u]
    · nlinarith only [a, mul_nonneg hv (sub_nonneg.mpr h),sq_nonneg v]
  have h2 : u ≤ 0 → v ≤ 0 → False := by
    intro hu hv
    rcases le_total u v with h|h
    · nlinarith only [a, mul_nonneg_of_nonpos_of_nonpos hv (sub_nonpos.mpr h),sq_nonneg v]
    · nlinarith only [b, mul_nonneg_of_nonpos_of_nonpos hu (sub_nonpos.mpr h),sq_nonneg u]
  rcases lt_or_ge u 0 with h|h
  · exact Or.inl ⟨h,lt_of_not_ge (h2 h.le)⟩
  · have e := lt_of_not_ge (h1 h)
    exact Or.inr ⟨e,lt_of_not_ge fun k => h2 k e.le⟩
end Altitude

open Altitude in
/-- Theorem 1.1. Every noncollinear finite real set spans an ordinary line. -/
theorem sylvester_gallai {P : Finset Point} (hn : noncollinear P) : 1 ≤ N P 2 := by
  obtain ⟨⟨a,b,p⟩,ht,hm⟩ := exists_min_image (triangles P)
    (fun t => h t.1 t.2.1 t.2.2) (exists_triangle hn)
  obtain ⟨hp,he⟩ := mem_filter.mp ht
  obtain ⟨ha,hp⟩ := mem_product.mp hp
  obtain ⟨hb,hp⟩ := mem_product.mp hp
  dsimp only at *
  have ne : a ≠ b := by rintro rfl; simp [area] at he
  have ha' : a ∈ onLine P (joinPair (a,b)) := mem_onLine.mpr ⟨ha,left_mem_affineSpan_pair _ _ _⟩
  have hb' : b ∈ onLine P (joinPair (a,b)) := mem_onLine.mpr ⟨hb,right_mem_affineSpan_pair _ _ _⟩
  have pair := @projection_lt P a b p hp he hm
  apply card_pos.mpr
  refine ⟨joinPair (a,b), mem_rich.mpr ⟨join_mem ha hb ne, card_eq_two.mpr ⟨a,b,ne,?_⟩⟩⟩
  ext z
  rw [mem_insert,mem_singleton]
  constructor
  · intro hz
    by_contra! H
    have ab := opposite (pair ha' hb' ne) (pair hb' ha' ne.symm)
    have za := opposite (pair hz ha' H.1) (pair ha' hz H.1.symm)
    have zb := opposite (pair hz hb' H.2) (pair hb' hz H.2.symm)
    rcases ab with h|h <;> rcases za with h'|h' <;> rcases zb with h''|h'' <;>
      linarith only [h.1,h.2,h'.1,h'.2,h''.1,h''.2]
  · rintro (rfl|rfl)
    · exact ha'
    · exact hb'

end Orchard
