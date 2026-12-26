module

public import Orchard.Defect

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Orchard
variable {G : Type*} [AddCommGroup G]

lemma third_comm (x y : G) : third x y = third y x := by unfold third; abel
lemma third_inv (x y : G) : third x (third x y) = y := by unfold third; abel
lemma third_eq_left (x y : G) : third x y = x ↔ third x x = y := by
  rw [← (third_inj x).eq_iff (a := third x y) (b := x), third_inv, eq_comm]
lemma third_eq_right (x y : G) : third x y = y ↔ third y y = x := by
  rw [third_comm x y, third_eq_left]

def valid (A : Finset G) := (A ×ˢ A).filter fun p =>
  third p.1 p.2 ∈ A ∧ p.1 ≠ p.2 ∧ third p.1 p.2 ≠ p.1 ∧ third p.1 p.2 ≠ p.2
def flex (A : Finset G) := A.filter fun x => third x x = x
def gaps (A : Finset G) := A.filter fun x => third x x ∉ A

omit [AddCommGroup G] in
private lemma count_graph (A : Finset G) (f : G → G) (p : G → Prop) [DecidablePred p]
    (h : ∀ x ∈ A, p x → f x ∈ A) :
    ((A ×ˢ A).filter fun z => p z.1 ∧ f z.1 = z.2).card = (A.filter p).card := by
  apply card_bij fun z _ => z.1
  · intro z hz
    obtain ⟨ha, hp, _⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_product.mp ha).1, hp⟩
  · rintro ⟨x,y⟩ ha ⟨x',y'⟩ hb e
    change x = x' at e
    subst x'
    exact Prod.ext rfl ((mem_filter.mp ha).2.2.symm.trans (mem_filter.mp hb).2.2)
  · intro x hx
    obtain ⟨ha,hp⟩ := mem_filter.mp hx
    exact ⟨(x,f x), mem_filter.mpr ⟨mem_product.mpr ⟨ha,h x ha hp⟩, hp,rfl⟩, rfl⟩

omit [AddCommGroup G] in
private lemma count_swap (A : Finset G) (p : G × G → Prop) [DecidablePred p] :
    ((A ×ˢ A).filter fun z => p (z.2, z.1)).card = ((A ×ˢ A).filter p).card := by
  apply card_bij fun z _ => z.swap
  · simp only [mem_filter,mem_product, Prod.fst_swap, Prod.snd_swap]
    rintro ⟨x,y⟩ ⟨⟨hx,hy⟩,hp⟩
    exact ⟨⟨hy,hx⟩,hp⟩
  · exact fun _ _ _ _ h => Prod.swap_injective h
  · rintro ⟨x,y⟩ h
    obtain ⟨ha,hp⟩ := mem_filter.mp h
    exact ⟨(y,x), mem_filter.mpr ⟨mem_product.mpr (mem_product.mp ha).symm, hp⟩,rfl⟩

/-- Ordered chord identity, including all repetitions and all missing third points. -/
theorem triple_identity (A : Finset G) :
    (valid A).card + (errors A).card + 3 * A.card =
      A.card * A.card + 2 * (flex A).card + 3 * (gaps A).card := by
  let p := fun x : G => third x x ∈ A
  let q := fun x : G => third x x = x
  let s := A ×ˢ A
  let d := s.filter fun z => p z.1 ∧ z.1 = z.2
  let b := s.filter fun z => p z.1 ∧ third z.1 z.1 = z.2
  let c := s.filter fun z => p z.2 ∧ third z.2 z.2 = z.1
  let e := s.filter fun z => q z.1 ∧ z.1 = z.2
  have hd : d.card = (A.filter p).card := count_graph A id p (fun _ h _ => h)
  have hb : b.card = (A.filter p).card := count_graph A (fun x => third x x) p (fun _ _ h => h)
  have hc : c.card = b.card :=
    count_swap A (fun z => p z.1 ∧ third z.1 z.1 = z.2)
  have he : e.card = (flex A).card := count_graph A id q (fun _ h _ => h)
  have ht : (A.filter p).card + (gaps A).card = A.card := card_filter_add_card_filter_not p
  have hs : s.card = A.card * A.card := card_product A A
  have h : (valid A).card + (errors A).card + d.card + b.card + c.card =
      s.card + 2 * e.card := by
    change _ = (A ×ˢ A).card + 2 * e.card
    unfold valid errors
    dsimp only [d, b, c, e, s, p, q]
    rw [card_filter, card_filter, card_filter, card_filter, card_filter, card_filter,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
      mul_sum, ← sum_const_nat (s := A ×ˢ A) (m := 1) (f := fun _ => 1) (by simp) |>.trans
        (Nat.mul_one _), ← sum_add_distrib]
    apply sum_congr rfl
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    dsimp only at *
    by_cases h : x = y
    · subst y
      by_cases t : third x x = x
      · simp [t,hx]
      · by_cases u : third x x ∈ A <;> simp [u,t]
    · have l := third_eq_left x y
      have r := third_eq_right x y
      by_cases t : third x y = x
      · have ne : third x y ≠ y := fun heq => h (t.symm.trans heq)
        simp [h, t, hx, hy, l.mp t, mt r.mpr ne]
      by_cases u : third x y = y
      · simp [h, u, hy, hx, r.mp u, mt l.mpr t]
      by_cases v : third x y ∈ A <;> simp [h,v,t,u,mt l.mpr t,mt r.mpr u]
  omega

/-- Only the multiplicities of doubling and the number of real flexes are needed. -/
structure TorsionBounds (A : Finset G) : Prop where
  two : ∀ t, (A.filter fun x => third x x = t).card ≤ 4
  three : (flex A).card ≤ 3

theorem gap_bound (A : Finset G) (h : TorsionBounds A) :
    A.card * (gaps A).card ≤ 8 * (errors A).card := by
  apply missing_matching A (gaps A) id id 4 (Function.injective_id.injOn)
    (Function.injective_id.injOn) (fun _ h => (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  intro t
  refine (card_le_card ?_).trans (h.two t)
  intro x hx
  obtain ⟨hx, he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1, he⟩

theorem valid_bound (A : Finset G) (h : TorsionBounds A) (hm : 48 ≤ A.card) :
    2 * (valid A).card + (errors A).card + 6 * A.card ≤ 2 * (A.card * A.card) + 12 := by
  have h₁ := gap_bound A h
  have h₂ := Nat.mul_le_mul_right (gaps A).card hm
  have h₃ := h.three
  have h₄ := triple_identity A
  omega

end Orchard
