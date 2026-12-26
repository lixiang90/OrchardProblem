module

public import Orchard.Examples
public import Orchard.Seven
public import Orchard.Extremal

/-! Four certified exceptions and exact maxima for seven and sixteen points. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset
open scoped Classical

/-- Each triple through a fixed point uses two other points. -/
lemma triple_degree (P : Finset Point) :
    3 * N P 3 ≤ P.card * ((P.card-1)/2) := by
  let T := fun p : Point => (rich P 3).filter fun l => p ∈ l
  have hs (p) (hp : p ∈ P) : (T p).card ≤ (P.card-1)/2 := by
    have hi : T p ⊆ through (P.erase p) p := by
      intro l hl
      obtain ⟨hr,hm⟩ := mem_filter.mp hl
      obtain ⟨hl,hc⟩ := mem_rich.mp hr
      have h : onLine (P.erase p) l = (onLine P l).erase p := by
        ext
        simp [and_assoc]
      have he : (onLine (P.erase p) l).card = 2 := by
        rw [h,card_erase_of_mem (mem_onLine.mpr ⟨hp,hm⟩),hc]
      exact mem_filter.mpr ⟨mem_rich.mpr ⟨mem_spanned_of_two hl
        (by omega : 1 < (onLine (P.erase p) l).card),he⟩,hm⟩
    have h := through_double (notMem_erase p P)
    rw [card_erase_of_mem hp] at h
    have := card_le_card hi
    omega
  have ht := sum_le_sum hs
  rw [sum_const,smul_eq_mul] at ht
  apply le_trans _ ht
  unfold T
  simp_rw [card_filter]
  rw [sum_comm]
  simp_rw [← card_filter]
  have he (l) (hl : l ∈ rich P 3) :
      (P.filter fun p => p ∈ l).card = 3 := (mem_rich.mp hl).2
  rw [sum_const_nat he,mul_comm]
  exact le_rfl

lemma triple_sg {P : Finset Point} (h : 4 ≤ P.card) (ht : 0 < N P 3) : 1 ≤ N P 2 := by
  obtain ⟨l,hl⟩ := card_pos.mp ht
  apply sylvester_gallai
  refine ⟨by omega,?_⟩
  intro k hk
  by_contra! n
  have he : onLine P k = P := eq_of_subset_of_card_le (filter_subset _ _) n
  have hc : l = k := by
    obtain ⟨⟨a,b⟩,hab,e⟩ := mem_image.mp (mem_rich.mp hl).1
    obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp hab
    have ha' : a ∈ onLine P k := he.symm ▸ ha
    have hb' : b ∈ onLine P k := he.symm ▸ hb
    exact e.symm.trans (join_eq hk (mem_onLine.mp ha').2 (mem_onLine.mp hb').2 ne)
  have := (mem_rich.mp hl).2
  rw [hc,he] at this
  omega

def maximumAt (n m : ℕ) : Prop :=
  IsGreatest {t | ∃ P : Finset Point, P.card = n ∧ N P 3 = t} m

theorem seven_exact : maximumAt 7 6 := by
  have h : ∀ P : Finset Point, P.card = 7 → N P 3 ≤ 6 := by
    intro P hp
    by_contra! ht
    have := triple_sg (P := P) (by omega) (by omega)
    have hb := general_bound P
    rw [hp] at hb
    omega
  refine ⟨⟨_,Seven.size,le_antisymm (h _ Seven.size) Seven.counterexample⟩,?_⟩
  rintro _ ⟨P,hp,rfl⟩
  exact h P hp

theorem sixteen_exact : maximumAt 16 37 := by
  have h : ∀ P : Finset Point, P.card = 16 → N P 3 ≤ 37 := by
    intro P hp
    have hb := triple_degree P
    rw [hp] at hb
    omega
  obtain ⟨P,hp,ht⟩ := Cert.witness16
  refine ⟨⟨P,hp,le_antisymm (h P hp) ht⟩,?_⟩
  rintro _ ⟨Q,hq,rfl⟩
  exact h Q hq

def exceptional (n : ℕ) : Prop :=
  ∃ P : Finset Point, P.card = n ∧ orchardNumber n < N P 3

theorem four_exceptions (n : ℕ) (hn : n ∈ ({7,11,16,19} : Finset ℕ)) :
    exceptional n := by
  simp only [mem_insert,mem_singleton] at hn
  rcases hn with rfl|rfl|rfl|rfl
  · exact ⟨_,Seven.size,lt_of_lt_of_le (by decide) Seven.counterexample⟩
  · obtain ⟨P,hp,h⟩ := Cert.witness11
    exact ⟨P,hp,lt_of_lt_of_le (by decide) h⟩
  · obtain ⟨P,hp,h⟩ := Cert.witness16
    exact ⟨P,hp,lt_of_lt_of_le (by decide) h⟩
  obtain ⟨P,hp,h⟩ := Cert.witness19
  exact ⟨P,hp,lt_of_lt_of_le (by decide) h⟩

theorem cutoff_twenty {k : ℕ} (h : OrchardFrom k) : 20 ≤ k := by
  by_contra! hk
  obtain ⟨P,hp,ht⟩ := four_exceptions 19 (by decide)
  have he := h P (by omega)
  rw [hp] at he
  exact ht.not_ge he

end Orchard
