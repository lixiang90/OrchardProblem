module

public import Orchard.Packet

/-! Interpret a certificate as constraints on a labelled real point set.
The grid only needs the collinearities used in the finite chart. -/
@[expose] public section
noncomputable section
namespace Orchard.Gaps.Cert
open Finset
open scoped Classical
variable {P : Finset Point} {v : ℕ}

def Fits (P : Finset Point) (v : ℕ) : Prop :=
  let u := v >>> 2
  if v%4 = 0 then
    ∃ f : Label → Point, Function.Injective f ∧ (∀ i, f i ∈ P) ∧
      (∀ l ∈ spanned P, (onLine P l).card ≤ 3) ∧
      ∀ i j k, has (u >>> 45) i j k ↔
        i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ f k ∈ joinPair (f i,f j)
  else if v%4 = 1 then
    ∃ f : Label → Point, Function.Injective f ∧ (∀ p, p ∈ P ↔ ∃ i, f i = p) ∧
      (∀ l ∈ spanned P, (onLine P l).card ≤ 3) ∧
      (∀ i j, i ≠ j → ((adj (u >>> 10) i).testBit j.val ↔ joinPair (f i,f j) ∈ rich P 2)) ∧
      cleanEdges P = ∅
  else
    ∃ (Q : Finset Point) (f : ℕ → Point) (X Y : Point → ℝ) (x y : ℕ → ℝ),
      Q ⊆ P ∧ Frame Q X Y ∧ Increasing x ∧ Increasing y ∧
      (∀ i < 18, f i ∈ Q ∧ X (f i) = x (i/2) ∧ Y (f i) = y (row ((u >>> 1140)%2^72) i)) ∧
      (∀ i j, i < j → j < 18 → f i ≠ f j) ∧
      (∀ i j k, i < j → j < k → k < 18 → edge (u%2^1140) i j k →
        f k ∈ joinPair (f i,f j))

theorem Fits.possible (h : Fits P v) : Orchard.Gaps.Cert.possible v := by
  unfold Fits at h
  unfold Orchard.Gaps.Cert.possible
  dsimp only at h ⊢
  split_ifs at h ⊢
  · obtain ⟨f,inj,hf,h₃,rel⟩ := h
    refine ⟨P,f,inj,?_,fun i j k ij ik jk e => (rel i j k).mpr ⟨ij,ik,jk,e⟩⟩
    intro i j k e
    obtain ⟨ij,ik,jk,hk⟩ := (rel i j k).mp e
    have hl := join_mem (hf i) (hf j) (inj.ne ij)
    have sub : ({f i,f j,f k} : Finset Point) ⊆ onLine P (joinPair (f i,f j)) :=
      insert_subset (mem_onLine.mpr ⟨hf i,left_mem_affineSpan_pair _ _ _⟩)
        (insert_subset (mem_onLine.mpr ⟨hf j,right_mem_affineSpan_pair _ _ _⟩)
          (singleton_subset_iff.mpr (mem_onLine.mpr ⟨hf k,hk⟩)))
    have eq : ({f i,f j,f k} : Finset Point).card = 3 := by
      rw [card_insert_of_notMem (by simp [inj.ne ij,inj.ne ik]),card_pair (inj.ne jk)]
    have same := eq_of_subset_of_card_le sub ((h₃ _ hl).trans eq.ge)
    exact ⟨mem_rich.mpr ⟨hl,same.symm ▸ eq⟩,same.symm⟩
  · exact ⟨P,h⟩
  obtain ⟨Q,f,X,Y,x,y,_,F,hx,hy,pts,ne,rel⟩ := h
  refine ⟨x,y,hx,hy,?_⟩
  intro i j k ij jk hk he
  obtain ⟨hi,xi,yi⟩ := pts i (by omega)
  obtain ⟨hj,xj,yj⟩ := pts j (by omega)
  obtain ⟨hk',xk,yk⟩ := pts k hk
  have hh := (F.line _ hi _ hj (ne i j ij (by omega)) _ hk').mp (rel i j k ij jk hk he)
  rw [xi,xj,xk,yi,yj,yk] at hh
  linarith only [hh]

theorem packet_unrealizable {n : ℕ} (w : Packet n) (hv : v ∈ w.data) : ¬ Fits P v :=
  fun h => w.exclude v hv h.possible

end Orchard.Gaps.Cert
