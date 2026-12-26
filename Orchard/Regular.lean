module

public import Orchard.Ordinary

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Orchard
variable {X P : Finset Point} {p : Point}

def rays (X : Finset Point) (p : Point) := X.image fun x => joinPair (p,x)

/-- Incidence data of the regular polygon with its directions, after a
projective change avoiding infinity. No bound on ordinary lines of an
edited configuration is assumed. -/
structure PolygonData (X : Finset Point) : Prop where
  base : X.card = 2 * N X 2
  tangent : ∀ x, (star (rich X 2) x).card ≤ 2
  remove : ∀ x ∈ X, X.card ≤ 4 * (star (rich X 3) x).card + 4
  directions : ∀ p ∉ X, X.card ≤ 2 * (rays X p).card

lemma on_insert (X : Finset Point) {l : Flat} (hp : p ∈ l) :
    onLine (insert p X) l = insert p (onLine X l) := by
  ext x
  simp only [mem_onLine,mem_insert]
  constructor
  · rintro ⟨he|hx,hl⟩
    · exact Or.inl he
    · exact Or.inr ⟨hx,hl⟩
  · rintro (rfl|⟨hx,hl⟩)
    · exact ⟨Or.inl rfl,hp⟩
    · exact ⟨Or.inr hx,hl⟩

lemma rays_fiber (hp : p ∉ X) {l : Flat} (hl : l ∈ rays X p) :
    l ∈ spanned (insert p X) ∧ p ∈ l ∧
    (X.filter fun x => joinPair (p,x) = l) = onLine X l := by
  obtain ⟨x,hx,eq⟩ := mem_image.mp hl
  have hs : l ∈ spanned (insert p X) := by
    rw [← eq]
    exact join_mem (mem_insert_self _ _) (mem_insert_of_mem hx) (fun e => hp (e.symm ▸ hx))
  have hpl : p ∈ l := by rw [← eq]; exact left_mem_affineSpan_pair _ _ _
  refine ⟨hs,hpl,?_⟩
  ext y
  rw [mem_filter, mem_onLine]
  refine ⟨fun ⟨hy,he⟩ => ⟨hy,?_⟩, fun ⟨hy,h⟩ =>
    ⟨hy,join_eq hs hpl h (fun e => hp (e.symm ▸ hy))⟩⟩
  rw [← he]
  exact right_mem_affineSpan_pair _ _ _

/-- At least m directions from p, and at most two tangents, force many
singleton lines. This avoids needing a sharp concurrency theorem for 1.2. -/
lemma add_pencil (D : PolygonData X) (hp : p ∉ X) :
    X.card ≤ 4 * (star (rich (insert p X) 2) p).card + 4 := by
  let T := rays X p
  let A := star (rich (insert p X) 2) p
  let B := star (rich X 2) p
  have he : X.card = ∑ l ∈ T, (onLine X l).card := by
    exact (card_eq_sum_card_image (fun x => joinPair (p,x)) X).trans
      (sum_congr rfl fun l hl => congrArg card (rays_fiber hp hl).2.2)
  have hs : ∀ l ∈ T, 3 ≤ (onLine X l).card + (if l ∈ A then 2 else 0) +
        (if l ∈ B then 1 else 0) := by
    intro l hl
    obtain ⟨hs,hpl,_⟩ := rays_fiber hp hl
    have hpos : 0 < (onLine X l).card := by
      obtain ⟨x,hx,eq⟩ := mem_image.mp hl
      exact card_pos.mpr ⟨x,mem_onLine.mpr ⟨hx,by rw [← eq]; exact right_mem_affineSpan_pair _ _ _⟩⟩
    by_cases h : (onLine X l).card = 1
    · have ha : l ∈ A := by
        refine mem_filter.mpr ⟨mem_rich.mpr ⟨hs,?_⟩,hpl⟩
        rw [on_insert X hpl,card_insert_of_notMem (show p ∉ onLine X l from
          fun h => hp (mem_onLine.mp h).1),h]
      rw [ite_eq_left ha]
      omega
    by_cases h₂ : (onLine X l).card = 2
    · have hb : l ∈ B := mem_filter.mpr ⟨mem_rich.mpr
        ⟨mem_spanned_of_two hs (by omega : 1 < (onLine X l).card),h₂⟩,hpl⟩
      rw [ite_eq_left hb]
      omega
    omega
  have hu := sum_le_sum hs
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,← he,
    ← sum_filter,← sum_filter, sum_const, sum_const,smul_eq_mul,smul_eq_mul] at hu
  have ca : (T.filter fun l => l ∈ A).card ≤ A.card :=
    card_le_card fun _ h => (mem_filter.mp h).2
  have cb : (T.filter fun l => l ∈ B).card ≤ 2 :=
    (card_le_card (show T.filter (fun l => l ∈ B) ⊆ B from fun _ h =>
      (mem_filter.mp h).2)).trans (D.tangent p)
  have hd : X.card ≤ 2*T.card := D.directions p hp
  change X.card ≤ 4*A.card + 4
  omega

lemma del_pencil (D : PolygonData X) (hp : p ∈ X) :
    X.card ≤ 4 * (star (rich (X.erase p) 2) p).card + 4 := by
  have h : star (rich X 3) p ⊆ star (rich (X.erase p) 2) p := by
    intro l hl
    obtain ⟨hr,hpl⟩ := mem_filter.mp hl
    obtain ⟨hs,hc⟩ := mem_rich.mp hr
    have he : (onLine (X.erase p) l).card = 2 := by
      rw [show onLine (X.erase p) l = (onLine X l).erase p from filter_erase _ _ _,
        card_erase_of_mem (mem_onLine.mpr ⟨hp,hpl⟩),hc]
    exact mem_filter.mpr ⟨mem_rich.mpr
      ⟨mem_spanned_of_two hs (by omega : 1 < (onLine (X.erase p) l).card),he⟩,hpl⟩
  exact (D.remove p hp).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_le_card h)) _)

lemma changed_pencil (D : PolygonData X) (hp : p ∈ edits X P) :
    X.card ≤ 4 * (star (rich P 2) p).card + 4 + 4 * (edits X P).card := by
  have step : ∀ Y : Finset Point, p ∉ edits Y P → edits Y P ⊆ edits X P →
      X.card ≤ 4 * (star (rich Y 2) p).card + 4 →
      X.card ≤ 4 * (star (rich P 2) p).card + 4 + 4 * (edits X P).card := by
    intro Y he hy h
    have t := survive_pencil (T := star (rich Y 2) p) (filter_subset _ _)
      (fun _ h => (mem_filter.mp h).2) he
    have := card_le_card hy
    omega
  rcases mem_union.mp hp with hp|hp
  · obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    refine step (X.erase p) (by simp [edits,hb]) ?_ (del_pencil D ha)
    intro x hx
    simp only [edits,mem_union,mem_sdiff,mem_erase] at *
    by_cases h : x = p
    · subst x; tauto
    tauto
  · obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    refine step (insert p X) (by simp [edits,ha]) ?_ (add_pencil D hb)
    intro x hx
    simp only [edits,mem_union,mem_sdiff,mem_insert] at *
    by_cases h : x = p
    · subst x; tauto
    tauto

theorem polygon_ordinary (D : PolygonData X) (hn : 16*(edits X P).card + 4 ≤ P.card) :
    P.card ≤ 2 * N P 2 := by
  by_cases h : X = P
  · subst X
    exact D.base.le
  have hh : (edits X P).Nonempty := by
    by_contra! he
    apply h
    ext x
    have hw : x ∉ edits X P := by simp [he]
    simp only [edits,mem_union,mem_sdiff] at hw
    tauto
  obtain ⟨p,hp⟩ := hh
  have h₁ := changed_pencil D hp
  have h₂ := away hp (fun x _ => D.tangent x)
  have h₃ := size_edits X P
  have h₄ := D.base
  omega

end Orchard
