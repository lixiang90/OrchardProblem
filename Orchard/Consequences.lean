module

public import Orchard.Transport
public import Orchard.Sylvester

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Orchard

variable {P X : Finset Point}

/-- Local incidence facts for the exact configuration (1.1). -/
def PolygonFacts : Prop :=
  ∀ X : Finset Point, PolygonModel X → 8 ≤ X.card → PolygonData X

lemma line_spanned (h : LineModel X) (hn : 2 + (edits X P).card ≤ P.card) :
    ∃ l ∈ spanned P, (P \ onLine P l).card ≤ (edits X P).card := by
  obtain ⟨l,⟨a,b,ne,he⟩,hx⟩ := h
  have hh : P \ onLine P l ⊆ edits X P := by
    intro x h
    obtain ⟨hp,hn⟩ := mem_sdiff.mp h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hp,fun e => hn (mem_onLine.mpr ⟨hp,hx x e⟩)⟩)
  have hs := card_le_card hh
  have he' := card_sdiff_add_card_eq_card (show onLine P l ⊆ P from filter_subset _ _)
  have hl : l ∈ spanned ({a,b} : Finset Point) := by
    rw [← he]
    exact join_mem (by simp) (by simp) ne
  exact ⟨l,mem_spanned_of_two hl (by omega : 1 < (onLine P l).card),hs⟩

/-- Incidence consequences of the forward structure theorem for K = 1.
The covering line must be spanned, as is automatic for large configurations. -/
def StructureAtOne (b : ℕ) : Prop :=
  ∀ R : Finset Point, b ≤ R.card → N R 2 ≤ R.card →
    ∃ P : Finset Point, P.card = R.card ∧ N P 2 = N R 2 ∧
    (noncollinear R → noncollinear P) ∧ (
    (∃ l ∈ spanned P, (P \ onLine P l).card ≤ b) ∨
    (∃ X, PolygonData X ∧ (edits X P).card ≤ b) ∨ (∃ X, CosetModel X ∧ (edits X P).card ≤ b))

def DiracMotzkinFrom (n : ℕ) : Prop :=
  ∀ P : Finset Point, n ≤ P.card → noncollinear P → P.card ≤ 2 * N P 2

lemma at_one (s : FullStructure) (poly : PolygonFacts) : ∃ b : ℕ, StructureAtOne b := by
  obtain ⟨c,B,_,hs⟩ := s
  obtain ⟨L,hL⟩ := exists_nat_gt (Real.exp (Real.exp (c : ℝ)))
  refine ⟨L+B+8,?_⟩
  intro P hn hf
  have hh : Large P 1 c := by
    unfold Large
    rw [one_pow,mul_one]
    exact hL.le.trans (Nat.cast_le.mpr (by omega))
  have hk : Few P 1 := by simpa [Few] using (Nat.cast_le (α := ℝ)).mpr hf
  obtain ⟨Q,X,⟨v⟩,hx,he⟩ := hs 1 (by norm_num) P hh hk
  rw [mul_one,Nat.cast_le] at he
  refine ⟨Q,v.size,v.ordinary,v.nc,?_⟩
  have hv := v.size
  have hsize := size_edits X Q
  rcases hx with h|h|h
  · obtain ⟨l,hl,he'⟩ := line_spanned h (P := Q) (by omega)
    exact Or.inl ⟨l,hl,by omega⟩
  · exact Or.inr (Or.inl ⟨X,poly X h (by omega),by omega⟩)
  · exact Or.inr (Or.inr ⟨X,h,by omega⟩)

lemma coset_count (h : CosetModel X) :
    ∃ f : ℕ, N X 2 + f = X.card ∧
      6 * N X 3 + 3*X.card = X.card*X.card + 2*f := by
  obtain ⟨_,_,G,inst,D,C,H,g,_,hg,_,hl⟩ := h
  refine ⟨(flex C.labels).card,C.closed_counts ?_⟩
  intro x hx y hy
  rw [hl]
  have e : third x y - g = -((x-g) + (y-g) + (g+g+g)) := by unfold third; abel
  rw [e]
  exact H.neg_mem (H.add_mem (H.add_mem ((hl _).mp hx) ((hl _).mp hy)) hg)

/-- The local edit bound works for arbitrary configurations, even if many
points are removed from a single line. -/
theorem edit_bound (P X : Finset Point) :
    N P 2 ≤ N X 2 + (edits X P).card * P.card := by
  let f (x : Point) := P.image fun y => joinPair (x,y)
  have h : rich P 2 ⊆ rich X 2 ∪ (edits X P).biUnion f := by
    intro l hl
    by_cases he : l ∈ rich X 2
    · exact mem_union_left _ he
    obtain ⟨hs,hc⟩ := mem_rich.mp hl
    obtain ⟨x,hx,hxl⟩ := lost_point hs hc he
    have hx' : x ∈ edits X P := by
      simpa only [edits,union_comm] using hx
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (by omega : 1 < (onLine P l).card)
    obtain ⟨ha,hal⟩ := mem_onLine.mp ha
    obtain ⟨hb,hbl⟩ := mem_onLine.mp hb
    refine mem_union_right _ (mem_biUnion.mpr ⟨x,hx',?_⟩)
    by_cases hn : x = a
    · subst x
      exact mem_image.mpr ⟨b,hb,join_eq hs hxl hbl ne⟩
    exact mem_image.mpr ⟨a,ha,join_eq hs hxl hal hn⟩
  have hu := sum_le_card_nsmul (edits X P) (fun x => (f x).card) P.card
    (fun _ _ => card_image_le)
  rw [smul_eq_mul] at hu
  exact (card_le_card h).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans hu) _))

lemma line_ordinary (hl : LineModel X) : N X 2 ≤ 1 := by
  obtain ⟨l,⟨a,b,ne,e⟩,h⟩ := hl
  have hs : l ∈ spanned ({a,b} : Finset Point) := by
    rw [← e]
    exact join_mem (by simp) (by simp) ne
  have H : ∀ k ∈ rich X 2, k = l := by
    intro k hk
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp (mem_rich.mp hk).1
    obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hxy
    exact join_eq hs (h _ hx) (h _ hy) hn
  exact card_le_one.mpr fun a ha b hb => (H _ ha).trans (H _ hb).symm

/-- A quantitative converse for 1.5. For a base set X of any size the
coefficient is linear in the number of edits. Small polygons are covered
by the elementary pair bound. -/
theorem converse_1_5 (poly : PolygonFacts) (h : Model X) (P : Finset Point) :
    N P 2 ≤ (10 + 2 * (edits X P).card) * P.card := by
  have hx : N X 2 ≤ 4 * X.card + 1 := by
    rcases h with h|h|h
    · have := line_ordinary h
      omega
    · by_cases he : 8 ≤ X.card
      · have := (poly X h he).base
        omega
      have ha := general_bound X
      have hb := Nat.mul_le_mul_right X.card (show X.card ≤ 7 by omega)
      omega
    · obtain ⟨_,hc,_⟩ := coset_count h
      omega
  have he : X.card ≤ P.card + (edits X P).card := by
    simpa only [edits,union_comm] using size_edits P X
  have hm := edit_bound P X
  have hp := general_bound P
  by_cases hn : 5 ≤ P.card
  · nlinarith only [he,hm,hx,hn,Nat.mul_le_mul_left (edits X P).card hn]
  · have hb := Nat.mul_le_mul_right P.card (show P.card ≤ 4 by omega)
    exact (show N P 2 ≤ 2 * P.card by omega).trans (Nat.mul_le_mul_right _ (by omega))

/-- Combined upper and lower assertions for the numerical threshold. -/
theorem exact_maximum (s : IntermediateStructure) (facts : RealCubicFacts)
    (n : ℕ) (hn : coarseThreshold ≤ n) :
    IsGreatest {t | ∃ P : Finset Point, P.card = n ∧ N P 3 = t} (orchardNumber n) := by
  constructor
  · obtain ⟨P,hp,ht,_⟩ := attain n ((show 3 ≤ coarseThreshold by decide).trans hn)
    exact ⟨P,hp,ht⟩
  · rintro t ⟨P,hp,rfl⟩
    subst n
    exact theorem_1_3_of_geometry s facts P hn

end Orchard
