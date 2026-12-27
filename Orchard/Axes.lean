module

public import Orchard.Sector

/-! In coordinates with pq at infinity the pencils through p and q
become the two coordinate directions. All counts use the original lines. -/
@[expose] public section
noncomputable section
namespace Orchard.Gaps
open Finset
open scoped Classical

variable {P Q : Finset Point} {p q a b : Point} {l : Flat}

def off (P : Finset Point) (l : Flat) := P.filter fun x => x ∉ l

lemma off_mem : a ∈ off P l ↔ a ∈ P ∧ a ∉ l := mem_filter

lemma coord_with_scale (n : p ≠ q) (hq : ∀ x ∈ Q, x ∉ joinPair (p,q)) :
    ∃ X Y : Point → ℝ, Frame Q X Y ∧
      (∀ a ∈ Q, ∀ b ∈ Q, X a = X b ↔ area p a b = 0) ∧
      (∀ a ∈ Q, ∀ b ∈ Q, Y a = Y b ↔ area q a b = 0) ∧
      ∃ k : ℝ, k ≠ 0 ∧ ∀ a ∈ Q, ∀ b ∈ Q,
        Y a-Y b = k*area q a b/(area p q a * area p q b) := by
  obtain ⟨s,hs⟩ : ∃ s : ℝ, q.1 + s*q.2 - (p.1 + s*p.2) ≠ 0 := by
    by_cases h : q.1 = p.1
    · refine ⟨1,?_⟩
      intro he
      exact n (Prod.ext h.symm (by linarith))
    exact ⟨0,by simpa using sub_ne_zero.mpr h⟩
  let u (r : Point) := r.1+s*r.2
  let D (a) := area p q a
  let X (a) := (u a-u p)/D a
  let Y (a) := (u a-u q)/D a
  let k := u q-u p
  have hk : k ≠ 0 := hs
  have hd (a) (ha : a ∈ Q) : D a ≠ 0 := mt (mem_iff_area n).mpr (hq a ha)
  have x (a) (ha : a ∈ Q) (b) (hb : b ∈ Q) :
      X a-X b = k*area p a b/(D a*D b) := by
    have h₁ := hd a ha
    have h₂ := hd b hb
    unfold X
    field_simp
    simp only [k,u,D,area]
    ring
  have y (a) (ha : a ∈ Q) (b) (hb : b ∈ Q) :
      Y a-Y b = k*area q a b/(D a*D b) := by
    have h₁ := hd a ha
    have h₂ := hd b hb
    unfold Y
    field_simp
    simp only [k,u,D,area]
    ring
  have xx (a) (ha : a ∈ Q) (b) (hb : b ∈ Q) :
      X a = X b ↔ area p a b = 0 := by
    rw [← sub_eq_zero,x a ha b hb,div_eq_zero_iff]
    simp [hk,hd a ha,hd b hb]
  have yy (a) (ha : a ∈ Q) (b) (hb : b ∈ Q) :
      Y a = Y b ↔ area q a b = 0 := by
    rw [← sub_eq_zero,y a ha b hb,div_eq_zero_iff]
    simp [hk,hd a ha,hd b hb]
  refine ⟨X,Y,⟨?_,?_⟩,xx,yy,k,hk,y⟩
  · intro a ha b hb ex ey
    have h₁ := (xx a ha b hb).mp ex
    have h₂ := (yy a ha b hb).mp ey
    have dx : D a*(a.1-b.1) = (a.1-p.1)*area q a b - (a.1-q.1)*area p a b := by
      simp only [D,area]
      ring
    have dy : D a*(a.2-b.2) = (a.2-p.2)*area q a b - (a.2-q.2)*area p a b := by
      simp only [D,area]
      ring
    rw [h₁,h₂,mul_zero,mul_zero,sub_zero] at dx dy
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp dx).resolve_left (hd _ ha)))
      (sub_eq_zero.mp ((mul_eq_zero.mp dy).resolve_left (hd _ ha)))
  intro a ha b hb ne c hc
  have eq : area p a b * area q a c - area p a c * area q a b =
      D a * area a b c := by simp only [D,area]; ring
  rw [mem_iff_area ne,x a ha b hb,x a ha c hc,y a ha b hb,y a ha c hc]
  have h₁ := hd _ ha
  have h₂ := hd _ hb
  have h₃ := hd _ hc
  have e : area a b c = 0 ↔ area p a b * area q a c = area p a c * area q a b := by
    rw [← sub_eq_zero (a := area p a b * area q a c),eq,mul_eq_zero]
    simp [h₁]
  rw [e]
  field_simp

lemma coord (n : p ≠ q) (hq : ∀ x ∈ Q, x ∉ joinPair (p,q)) :
    ∃ X Y : Point → ℝ, Frame Q X Y ∧
      (∀ a ∈ Q, ∀ b ∈ Q, X a = X b ↔ area p a b = 0) ∧
      (∀ a ∈ Q, ∀ b ∈ Q, Y a = Y b ↔ area q a b = 0) := by
  obtain ⟨X,Y,F,hx,hy,_⟩ := coord_with_scale n hq
  exact ⟨X,Y,F,hx,hy⟩

lemma pencil_fibre {X : Point → ℝ} (hp : p ∈ P) (hl : l ∈ spanned P) (hpl : p ∈ l)
    (hx : ∀ a ∈ off P l, ∀ b ∈ off P l, X a = X b ↔ area p a b = 0) {a} (ha : a ∈ off P l) :
    ∃ k ∈ spanned P, p ∈ k ∧ k ≠ l ∧ a ∈ k ∧
      ((off P l).filter fun b => X b = X a) = (onLine P k).erase p := by
  obtain ⟨ha',n⟩ := off_mem.mp ha
  have ne : p ≠ a := by rintro rfl; contradiction
  let k := joinPair (p,a)
  have hk : k ∈ spanned P := join_mem hp ha' ne
  have pk : p ∈ k := left_mem_affineSpan_pair _ _ _
  have nl : k ≠ l := fun e => n (e ▸ (right_mem_affineSpan_pair ℝ p a : a ∈ k))
  refine ⟨k,hk,pk,nl,right_mem_affineSpan_pair _ _ _,?_⟩
  ext b
  constructor
  · intro hb
    obtain ⟨hb,he⟩ := mem_filter.mp hb
    obtain ⟨hb',no⟩ := off_mem.mp hb
    exact mem_erase.mpr ⟨fun e => no (e ▸ hpl),mem_onLine.mpr
      ⟨hb',(mem_iff_area ne).mpr ((hx _ ha _ hb).mp he.symm)⟩⟩
  intro hb
  obtain ⟨nb,hb⟩ := mem_erase.mp hb
  obtain ⟨hb,hbk⟩ := mem_onLine.mp hb
  have no : b ∉ l := fun e => nl ((join_eq hk hbk pk nb).symm.trans (join_eq hl e hpl nb))
  have hh := off_mem.mpr ⟨hb,no⟩
  exact mem_filter.mpr ⟨hh,((hx _ ha _ hh).mpr ((mem_iff_area ne).mp hbk)).symm⟩

lemma pairs_of_pencil {X : Point → ℝ} (hp : p ∈ P) (hl : l ∈ spanned P) (hpl : p ∈ l)
    (h : ∀ k ∈ spanned P, p ∈ k → k ≠ l → (onLine P k).card = 3)
    (hx : ∀ a ∈ off P l, ∀ b ∈ off P l, X a = X b ↔ area p a b = 0) :
    Paired X (off P l) := by
  intro a ha
  obtain ⟨k,hk,pk,nl,_,eq⟩ := pencil_fibre hp hl hpl hx ha
  rw [eq,card_erase_of_mem (mem_onLine.mpr ⟨hp,pk⟩),h k hk pk nl]

end Orchard.Gaps
