module

public import Orchard.Interpolation

/-! Chasles's nine-point lemma for a pair of triples of lines.
A separator at one point would give separators at its row and column,
then at all nine points. This contradicts the two independent cubics
in the kernel of evaluation. -/
@[expose] public section
noncomputable section
namespace Orchard.Interp
open Finset
open scoped Classical
abbrev I := Fin 3
abbrev IX := I × I
abbrev Array9 := IX → Hom
def rowSpec (X : Array9) (L : I → Lin) := ∀ i j k, L i (X (j,k)) = 0 ↔ i = j
def flip9 (X : Array9) : Array9 := fun x => X x.swap
def separates (X : Array9) (i : IX) := ∃ a : Coeff, V (X i) a ≠ 0 ∧
    ∀ j, j ≠ i → V (X j) a = 0
variable {X : Array9} {L M : I → Lin}

lemma switch9 {i j : I} : separates (flip9 X) (j,i) ↔ separates X (i,j) := by
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨a,ha,fun ⟨x,y⟩ hn => h (y,x) (fun e => hn (congrArg Prod.swap e))⟩
  rintro ⟨a,ha,h⟩
  exact ⟨a,ha,fun ⟨x,y⟩ hn => h (y,x) (fun e => hn (congrArg Prod.swap e))⟩

lemma three (i : I) : ∃ u v : I, u ≠ i ∧ v ≠ i ∧ ∀ k : I, k ≠ i → u = k ∨ v = k :=
  (by decide : ∀ i : I, ∃ u v : I, u ≠ i ∧ v ≠ i ∧ ∀ k : I, k ≠ i → u = k ∨ v = k) i

lemma shift9 (hL : rowSpec X L) (hM : rowSpec (flip9 X) M) {i j : I}
    (h : separates X (i,j)) (k : I) : separates X (i,k) := by
  by_cases ne : k = j
  · exact ne.symm ▸ h
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨u,v,hu,hv,hh⟩ := three i
  obtain ⟨w,hw,he⟩ : ∃ w : I, w ≠ k ∧ ∀ b : I, b ≠ k → b ≠ j → w = b :=
    (by decide : ∀ k j : I, k ≠ j → ∃ w : I, w ≠ k ∧ ∀ b : I, b ≠ k → b ≠ j → w = b) k j ne
  let c := code (product (L u) (L v) (M w))
  have hc (s t : I) : V (X (s,t)) c = 0 ↔ u = s ∨ v = s ∨ w = t := by
    rw [V_code,product_apply,mul_eq_zero,mul_eq_zero,hL,hL]
    exact or_congr_right (or_congr_right (hM w t s))
  refine ⟨c - (V (X (i,j)) c / V (X (i,j)) a) • a,?_,?_⟩
  · rw [map_sub,map_smul,smul_eq_mul,h (i,k) (by simp [ne]),mul_zero,sub_zero]
    exact mt (hc i k).mp (by simp [hu,hv,hw])
  rintro ⟨s,t⟩ hn
  rw [map_sub,map_smul,smul_eq_mul]
  by_cases hh' : (s,t) = (i,j)
  · rw [hh',div_mul_cancel₀ _ ha,sub_self]
  rw [h _ hh',mul_zero,sub_zero,hc]
  by_cases e : s = i
  · subst s
    exact .inr (.inr (he t (by simpa using hn) (by simpa using hh')))
  exact (hh _ e).imp_right Or.inl

def at9 (X : Array9) : Coeff →ₗ[ℝ] (IX → ℝ) where
  toFun a i := V (X i) a
  map_add' a b := by ext; simp
  map_smul' t a := by ext; simp

lemma rank9 (hs : ∀ i, separates X i) : Module.finrank ℝ (LinearMap.ker (at9 X)) = 1 := by
  choose c hc hz using hs
  have hh : Function.Surjective (at9 X) := by
    intro f
    refine ⟨∑ p, (f p / V (X p) (c p)) • c p,?_⟩
    funext q
    rw [map_sum,Finset.sum_apply,sum_eq_single q]
    · rw [map_smul,Pi.smul_apply,smul_eq_mul]
      exact div_mul_cancel₀ _ (hc q)
    · intro p _ hn
      rw [map_smul,Pi.smul_apply,smul_eq_mul]
      change _ * V (X q) (c p) = _
      rw [hz p q hn.symm,mul_zero]
    · simp
  have h := (at9 X).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hh,finrank_top] at h
  simp [IX,I,Coeff] at h
  exact Nat.add_left_cancel h

def rows9 (L : I → Lin) := code (product (L 0) (L 1) (L 2))

lemma rows9_zero {u} (h : ∃ i, L i u = 0) : V u (rows9 L) = 0 := by
  rw [rows9,V_code,product_apply]
  obtain ⟨i,hi⟩ := h
  have hh : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ j : I, j = 0 ∨ j = 1 ∨ j = 2) i
  rcases hh with rfl|rfl|rfl <;> simp [hi]

lemma distinct9 (hL : rowSpec X L) (hM : rowSpec (flip9 X) M) :
    ∃ u, V u (rows9 L) = 0 ∧ V u (rows9 M) ≠ 0 := by
  let a := X (0,0)
  let b := X (0,1)
  have h₀ : M 0 a = 0 := (hM 0 0 0).mpr rfl
  have h₁ : M 1 b = 0 := (hM 1 1 0).mpr rfl
  have n₀ : M 0 b ≠ 0 := mt (hM 0 1 0).mp (by decide)
  have n₁ : M 1 a ≠ 0 := mt (hM 1 0 0).mp (by decide)
  have n₂ : M 2 b ≠ 0 := mt (hM 2 1 0).mp (by decide)
  have hh : ∃ t : ℝ, t ≠ 0 ∧ M 2 a + t * M 2 b ≠ 0 := by
    by_cases e : M 2 a + M 2 b = 0
    · exact ⟨2,by norm_num,by intro h; exact n₂ (by linarith)⟩
    exact ⟨1,one_ne_zero,by simpa using e⟩
  obtain ⟨t,nt,ht⟩ := hh
  refine ⟨a+t • b,rows9_zero ⟨0,?_⟩,?_⟩
  · simp [a,b,hL 0 0 0 |>.mpr rfl,hL 0 0 1 |>.mpr rfl]
  rw [rows9,V_code,product_apply]
  simp [h₀,h₁,nt,n₀,n₁,ht]

theorem chasles (hL : rowSpec X L) (hM : rowSpec (flip9 X) M) (i j : I) :
    ¬ separates X (i,j) := by
  intro hs
  have h : ∀ t, separates X t := by
    rintro ⟨q,k⟩
    have e : rowSpec (flip9 (flip9 X)) L := hL
    exact switch9.mp (shift9 hM e (switch9.mpr (shift9 hL hM hs k)) q)
  let u : LinearMap.ker (at9 X) := ⟨rows9 M,by
    apply LinearMap.mem_ker.mpr
    funext ⟨q,k⟩
    exact rows9_zero ⟨k,(hM k k q).mpr rfl⟩⟩
  let v : LinearMap.ker (at9 X) := ⟨rows9 L,by
    apply LinearMap.mem_ker.mpr
    funext ⟨q,k⟩
    exact rows9_zero ⟨q,(hL q q k).mpr rfl⟩⟩
  obtain ⟨x,hx,nx⟩ := distinct9 hL hM
  obtain ⟨y,hy,ny⟩ := distinct9 hM (show rowSpec (flip9 (flip9 X)) L from hL)
  have nv : v ≠ 0 := by
    intro e
    have h : rows9 L = 0 := congrArg Subtype.val e
    exact ny (by rw [h,map_zero])
  have hm := (finrank_eq_one_iff_of_ne_zero v nv).mp (rank9 h)
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (show u ∈ Submodule.span ℝ {v} from
    by rw [hm]; trivial)
  have he : t • rows9 L = rows9 M := congrArg Subtype.val ht
  exact nx (by rw [← he,map_smul,hx,smul_zero])

end Orchard.Interp
