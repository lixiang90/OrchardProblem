module

public import Orchard.LocalCover

/-! Arbitrary pairs of remaining lines fit on a reducible cubic. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset Interp
open scoped Classical
variable {P : Finset Point}

lemma zero_on_two {l m : Flat} (hl : l ∈ spanned P) (hm : m ∈ spanned P) :
    ∃ F : CubicForm, ∀ k ∈ ({l,m} : Finset Flat), ∀ p ∈ onLine P k, ZeroAt F p := by
  obtain ⟨L,⟨u,hu⟩,h⟩ := form_on_line hl
  obtain ⟨M,⟨v,hv⟩,g⟩ := form_on_line hm
  have hh : ∃ w, L w ≠ 0 ∧ M w ≠ 0 := by
    by_cases a : M u = 0
    · by_cases b : L v = 0
      · exact ⟨u+v,by simp [b,hu],by simp [a,hv]⟩
      exact ⟨v,b,hv⟩
    exact ⟨u,hu,a⟩
  obtain ⟨w,hw,hw'⟩ := hh
  refine ⟨⟨product L M M,w,by simp [hw,hw']⟩,?_⟩
  intro k hk p hp
  change product L M M _ _ _ = 0
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · simp [h p hp]
  simp [g p hp]

lemma pack_lines (S : Finset Flag) (hs : S ⊆ germs P) :
    ∃ V : Finset CubicForm, 2 * V.card ≤ S.card + 1 ∧
      ∀ x ∈ S, ∃ F ∈ V, ∀ p ∈ onLine P x.l, ZeroAt F p := by
  by_cases h : 1 < S.card
  · obtain ⟨x,hx,y,hy,n⟩ := one_lt_card.mp h
    obtain ⟨F,hF⟩ := zero_on_two (mem_germs.mp (hs hx)).1 (mem_germs.mp (hs hy)).1
    let B := (S.erase x).erase y
    have hb : B.card + 2 = S.card := by
      have h₁ := card_erase_add_one hx
      have h₂ := card_erase_add_one (mem_erase.mpr ⟨n.symm,hy⟩ : y ∈ S.erase x)
      unfold B
      omega
    obtain ⟨V,hv,hw⟩ := pack_lines B
      ((erase_subset _ _).trans ((erase_subset _ _).trans hs))
    refine ⟨insert F V,by have := card_insert_le F V; omega,?_⟩
    intro z hz
    by_cases a : z = x
    · subst z
      exact ⟨F,mem_insert_self _ _,hF _ (by simp)⟩
    by_cases b : z = y
    · subst z
      exact ⟨F,mem_insert_self _ _,hF _ (by simp)⟩
    obtain ⟨G,hg,hh⟩ := hw z (mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,hz⟩⟩)
    exact ⟨G,mem_insert_of_mem hg,hh⟩
  rcases S.eq_empty_or_nonempty with h₀|⟨x,hx⟩
  · exact ⟨∅,by simp [h₀]⟩
  have he := card_pos.mpr ⟨x,hx⟩
  obtain ⟨F,hF⟩ := zero_on_line (mem_germs.mp (hs hx)).1
  refine ⟨{F},by rw [card_singleton]; omega,?_⟩
  intro y hy
  have e := card_le_one.mp (not_lt.mp h) y hy x hx
  subst y
  exact ⟨F,mem_singleton_self _,hF⟩
termination_by S.card
decreasing_by
  unfold B at *
  omega

lemma pack_by_point (S : Finset Flag) (hs : S ⊆ germs P) :
    ∃ V : Point → Finset CubicForm, 2 * (∑ p ∈ P, (V p).card) ≤ S.card + P.card ∧
      ∀ x ∈ S, ∃ F ∈ V x.p, ∀ p ∈ onLine P x.l, ZeroAt F p := by
  choose V hV hv using fun p : Point =>
    pack_lines (S.filter fun x => x.p = p) ((filter_subset _ _).trans hs)
  refine ⟨V,?_,fun x hx => hv x.p x (mem_filter.mpr ⟨hx,rfl⟩)⟩
  have h := sum_le_sum (s := P) (fun p _ => hV p)
  have ha : Set.MapsTo Flag.p (S : Set Flag) P :=
    fun _ h => (mem_onLine.mp (mem_germs.mp (hs h)).2).1
  rw [← mul_sum,sum_add_distrib,← card_eq_sum_card_fiberwise ha,sum_const,smul_eq_mul,
    mul_one] at h
  exact h

end Orchard
