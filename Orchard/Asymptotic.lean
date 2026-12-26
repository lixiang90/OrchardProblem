module

public import Orchard.Extremal
public import Orchard.Corollary

/-! A second route to Theorem 1.3. If the full forward structure theorem is
available, the cubic model itself supplies a group law. This route has an
unspecified cutoff and is independent of Proposition 5.3 and CubicLaw. -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Orchard

variable {X P : Finset Point}

lemma polygon_long_line (h : PolygonModel X) (hn : 8 + 6*(edits X P).card ≤ P.card) :
    ∃ l ∈ spanned P, P.card ≤ 4*(onLine P l).card := by
  have hs := size_edits X P
  obtain ⟨m,inst,hm,⟨W⟩⟩ := wheel_of_model h (by omega)
  obtain ⟨i,_,j,_,ne⟩ := one_lt_card.mp
    (show 1 < (univ : Finset (ZMod m)).card by rw [card_univ,ZMod.card]; omega)
  let l := W.axis i j
  have ht : univ.image W.D ⊆ onLine P l ∪ edits X P := by
    intro x hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    by_cases hp : W.D k ∈ P
    · exact mem_union_left _ (mem_onLine.mpr ⟨hp,W.dir_axis ne k⟩)
    exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨W.dmem _,hp⟩))
  have hv := (card_le_card ht).trans (card_union_le _ _)
  rw [card_image_of_injective _ W.di,card_univ,ZMod.card] at hv
  have hl : l ∈ spanned X := join_mem (W.dmem _) (W.dmem _) (fun h => ne (W.di h))
  exact ⟨l,mem_spanned_of_two hl (by omega),by omega⟩

/-- Uniform in the three possible models. -/
theorem model_orchard (h : Model X) (hn : 61*(edits X P).card + 64 ≤ P.card) :
    N P 3 ≤ orchardNumber P.card := by
  by_contra! he
  obtain ⟨_,hw⟩ := counter_budget (by omega : 3 ≤ P.card) he.le
  have no : ∀ l ∈ spanned P, P.card ≤ 4*(onLine P l).card → False := by
    intro l hl hk
    have hb := hw l hl
    rw [weight,offDiag_card] at hb
    have ht : 16 ≤ (onLine P l).card := by omega
    have := Nat.mul_le_mul_right (onLine P l).card ht
    omega
  rcases h with h|h|⟨F,hF,G,inst,D,_,_,_,_,_,hx,_⟩
  · obtain ⟨l,hl,hc⟩ := line_spanned h (P := P) (by omega)
    have := card_le_card_sdiff_add_card (s := P) (t := onLine P l)
    exact no l hl (by omega)
  · obtain ⟨l,hl,hc⟩ := polygon_long_line h (P := P) (by omega)
    exact no l hl hc
  · have hs : P \ regularPart P F ⊆ edits X P := by
      intro x h
      obtain ⟨hp,hn⟩ := mem_sdiff.mp h
      exact mem_union_right _ (mem_sdiff.mpr ⟨hp,fun h => hn (regular_of_rep D _ hp (hx x h).2)⟩)
    have ha : regularPart P F ⊆ P := (filter_subset _ _).trans (filter_subset _ _)
    have := card_le_card hs
    have eq := card_sdiff_add_card_eq_card ha
    obtain ⟨C,hC⟩ := D.label P
    exact he.not_ge (near_cubic ha C (D.torsion _) (D.pencil hF C hC) (by omega))

theorem orchard_of_full (s : FullStructure) : ∃ L, OrchardFrom L := by
  obtain ⟨c,B,_,hs⟩ := s
  obtain ⟨L,hL⟩ := exists_nat_gt (exp (exp (c : ℝ)))
  refine ⟨L + 61*B + 64,?_⟩
  intro P hn
  by_contra! he
  have ho := (counter_budget (by omega : 3 ≤ P.card) he.le).1
  have hh : Large P 1 c := by
    unfold Large
    rw [one_pow,mul_one]
    exact hL.le.trans (Nat.cast_le.mpr (by omega))
  have hk : Few P 1 := by simpa [Few] using (Nat.cast_le (α := ℝ)).mpr ho
  obtain ⟨Q,X,⟨v⟩,hx,hed⟩ := hs 1 (by norm_num) P hh hk
  rw [mul_one,Nat.cast_le] at hed
  have h := model_orchard hx (P := Q) (by rw [v.size]; omega)
  rw [v.count 3 (by decide),v.size] at h
  exact he.not_ge h

/-- Theorems 1.2, 1.3, 1.4 and Corollary 1.6 with one common premise. -/
theorem main_results (s : FullStructure) :
    (∃ L, DiracMotzkinFrom L ∧ OrchardFrom L) ∧ WeakStructure ∧ SlowStructure := by
  obtain ⟨a,ha⟩ := dirac_motzkin s
  obtain ⟨b,hb⟩ := orchard_of_full s
  exact ⟨⟨max a b,fun P h => ha P ((le_max_left _ _).trans h),
    fun P h => hb P ((le_max_right _ _).trans h)⟩,theorem_1_4 s,corollary_1_6 s⟩

end Orchard
