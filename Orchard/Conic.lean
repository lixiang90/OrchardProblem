module

public import Orchard.Interpolation

/-! A conic is a nonzero quadratic form with no three collinear zeros in
the chart. Seven of its points force every interpolating cubic to split. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset Interp
open scoped Classical

structure Conic where
  Q : Quad
  nz : ∃ u, Q u u ≠ 0
  arc : ∀ a b c : Point, Q (liftPt a) (liftPt a) = 0 → Q (liftPt b) (liftPt b) = 0 →
    Q (liftPt c) (liftPt c) = 0 → a ≠ b → c ≠ a → c ≠ b → c ∉ joinPair (a,b)

def hasQ (D : Conic) (p : Point) : Prop := D.Q (liftPt p) (liftPt p) = 0
def onConic (P : Finset Point) (D : Conic) := P.filter (hasQ D)

variable {D : Conic} {S P : Finset Point} {p : Point}

lemma conic_line (D : Conic) (P : Finset Point) (l : Flat)
    (hl : IsLine l) : (onLine (onConic P D) l).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,ne,nx,ny⟩ := two_lt_card.mp h
  obtain ⟨ha₀,hal⟩ := mem_onLine.mp ha
  obtain ⟨hb₀,hbl⟩ := mem_onLine.mp hb
  obtain ⟨hc₀,hcl⟩ := mem_onLine.mp hc
  obtain ⟨u,v,n,rfl⟩ := hl
  have hs : joinPair (u,v) ∈ spanned ({u,v} : Finset Point) := join_mem (by simp) (by simp) n
  exact D.arc a b c (mem_filter.mp ha₀).2 (mem_filter.mp hb₀).2 (mem_filter.mp hc₀).2
    ne nx.symm ny.symm (by rw [join_eq hs hal hbl ne]; exact hcl)

namespace Interp

lemma pair_line (hp : hasQ D p) (hs : ∀ x ∈ S, hasQ D x) (hc : S.card = 2)
    (hn : p ∉ S) : ∃ L : Lin, L (liftPt p) ≠ 0 ∧ ∀ q ∈ S, L (liftPt q) = 0 := by
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp hc
  simp only [mem_insert,mem_singleton,not_or] at hn
  refine ⟨line a b,mt (line_zero ne).mp (D.arc a b p (hs _ (by simp)) (hs _ (by simp))
    hp ne hn.1 hn.2),?_⟩
  intro q hq
  rw [line_zero ne]
  rcases mem_insert.mp hq with rfl|r
  · exact left_mem_affineSpan_pair _ _ _
  rw [mem_singleton.mp r]
  exact right_mem_affineSpan_pair _ _ _

lemma separates_seven (hs : ∀ x ∈ S, hasQ D x) (hc : S.card = 7) (hp : p ∈ S) :
    ∃ a : Coeff, V (liftPt p) a ≠ 0 ∧ ∀ q ∈ S, q ≠ p → V (liftPt q) a = 0 := by
  let U := S.erase p
  have hu : U.card = 6 := by rw [show U = S.erase p from rfl,card_erase_of_mem hp,hc]
  obtain ⟨A,ha,ca⟩ := exists_subset_card_eq (show 2 ≤ U.card by omega)
  have he := card_sdiff_add_card_eq_card ha
  obtain ⟨B,hb,cb⟩ := exists_subset_card_eq (show 2 ≤ (U \ A).card by omega)
  have h' := card_sdiff_add_card_eq_card hb
  have aux : ∀ T ⊆ U, T.card = 2 →
      ∃ L : Lin, L (liftPt p) ≠ 0 ∧ ∀ q ∈ T, L (liftPt q) = 0 :=
    fun _ ht ht' => pair_line (hs p hp) (fun x hx => hs x (mem_erase.mp (ht hx)).2)
      ht' (fun h => notMem_erase _ _ (ht h))
  obtain ⟨l,hl,hl'⟩ := aux A ha ca
  obtain ⟨m,hm,hm'⟩ := aux B (hb.trans sdiff_subset) cb
  obtain ⟨n,hn,hn'⟩ := aux ((U \ A) \ B) (sdiff_subset.trans sdiff_subset) (by omega)
  refine ⟨code (product l m n),by rw [V_code,product_apply]; exact mul_ne_zero hl (mul_ne_zero hm hn),?_⟩
  intro q hq hne
  rw [V_code,product_apply]
  by_cases h : q ∈ A
  · rw [hl' q h,zero_mul]
  by_cases hB : q ∈ B
  · rw [hm' q hB,zero_mul,mul_zero]
  rw [hn' q (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne,hq⟩,h⟩,hB⟩),mul_zero,mul_zero]

lemma interpolate (sep : ∀ p ∈ S, ∃ a : Coeff, V (liftPt p) a ≠ 0 ∧
    ∀ q ∈ S, q ≠ p → V (liftPt q) a = 0) : Function.Surjective (restrict S) := by
  choose c hc hz using fun p : ↥S => sep p p.property
  intro f
  refine ⟨∑ p : ↥S, (f p / V (liftPt p) (c p)) • c p,?_⟩
  funext q
  rw [map_sum,Finset.sum_apply,sum_eq_single q]
  · rw [map_smul,Pi.smul_apply,smul_eq_mul]
    exact div_mul_cancel₀ _ (hc q)
  · intro p _ hn
    rw [map_smul,Pi.smul_apply,smul_eq_mul]
    change _ * V (liftPt q) (c p) = _
    rw [hz p q q.property (fun e => hn (Subtype.ext e.symm)),mul_zero]
  · simp

lemma kernel_size (sep : Function.Surjective (restrict S)) :
    S.card + Module.finrank ℝ (LinearMap.ker (restrict S)) = 10 := by
  have h := (restrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sep,finrank_top] at h
  simpa [Coeff] using h

def lin (a : Hom) : Lin := a.1 • x + a.2.1 • y + a.2.2 • z

lemma lin_apply (a v : Hom) : lin a v = a.1*v.1+a.2.1*v.2.1+a.2.2*v.2.2 := rfl

def multiples (Q : Quad) : Hom →ₗ[ℝ] Coeff where
  toFun a := code ((lin a).smulRight Q)
  map_add' a b := by
    apply V_inj
    intro p
    simp [V_code,LinearMap.smulRight_apply,lin_apply]
    ring
  map_smul' t a := by
    apply V_inj
    intro p
    simp [V_code,LinearMap.smulRight_apply,lin_apply]
    ring

lemma V_multiple (Q : Quad) (a v : Hom) :
    V v (multiples Q a) = lin a v * Q v v := by
  change V v (code _) = _
  simp [V_code,LinearMap.smulRight_apply]

lemma multiples_inj (D : Conic) : Function.Injective (multiples D.Q) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨w,hw⟩ := D.nz
  have h (v) : lin a v * D.Q v v = 0 := by rw [← V_multiple,ha,map_zero]
  have e := (mul_eq_zero.mp (h w)).resolve_right hw
  have hz : ∀ v, lin a v = 0 := by
    intro v
    by_contra ne
    have h₁ := (mul_eq_zero.mp (h v)).resolve_left ne
    have h₂ := (mul_eq_zero.mp (h (v+w))).resolve_left (by simpa [e])
    have h₃ := (mul_eq_zero.mp (h (v-w))).resolve_left (by simpa [e])
    simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply] at h₂ h₃
    exact hw (by linarith)
  exact Prod.ext (by simpa [lin_apply] using hz (1,0,0))
    (Prod.ext (by simpa [lin_apply] using hz (0,1,0)) (by simpa [lin_apply] using hz (0,0,1)))

/-- A cubic vanishing on seven points of a conic is a multiple of it. -/
theorem conic_factor {F : CubicForm} (hs : ∀ x ∈ S, hasQ D x) (hc : 7 ≤ S.card)
    (hf : ∀ x ∈ S, F.eval (liftPt x) = 0) :
    ∃ L : Lin, (∃ v, L v ≠ 0) ∧ ∀ v, F.eval v = L v * D.Q v v := by
  obtain ⟨A,ha,he⟩ := exists_subset_card_eq hc
  have hh := kernel_size (interpolate (S := A) (fun _ => separates_seven (fun p hp => hs p (ha hp)) he))
  have eq : LinearMap.range (multiples D.Q) = LinearMap.ker (restrict A) := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨a,rfl⟩
      rw [LinearMap.mem_ker]
      funext p
      change V _ _ = 0
      rw [V_multiple,show D.Q (liftPt p) (liftPt p) = 0 from hs p (ha p.property),mul_zero]
    rw [LinearMap.finrank_range_of_inj (multiples_inj D)]
    simp [Hom,Module.finrank_prod]
    omega
  have hr : code F.tri ∈ LinearMap.range (multiples D.Q) := by
    rw [eq,LinearMap.mem_ker]
    funext p
    exact (V_code _ _).trans (hf p (ha p.property))
  obtain ⟨a,ha⟩ := hr
  have h (v) : F.eval v = lin a v * D.Q v v := by rw [← V_multiple,ha,V_code]; rfl
  obtain ⟨v,hv⟩ := F.nonzero
  exact ⟨_,⟨v,fun he => hv ((h v).trans (by rw [he,zero_mul]))⟩,h⟩

end Interp
end Orchard
