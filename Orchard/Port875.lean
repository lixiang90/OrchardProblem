module

public import Orchard.CubicParam
public import Orchard.Threshold
public import KyOrchard.ReverseUpper

/-!
# Comparing the two versions of the orchard problem

The imported argument uses sets defined by a determinant. Our lines are
affine subspaces. Only distinct pairs are used to generate either family.
The comparison is for every multiplicity, including non-generic sets.
-/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Orchard.Port875

def carrier (l : Flat) : Set Point := ↑l

lemma carrier_injective : Function.Injective carrier := by
  intro l m h
  ext p
  exact Set.ext_iff.mp h p

lemma line_eq {a b : Point} (h : a ≠ b) :
    KyOrchard.line a b = carrier (joinPair (a,b)) := by
  ext x
  change KyOrchard.Collinear a b x ↔ x ∈ joinPair (a,b)
  rw [mem_iff_area h,area,sub_eq_zero]
  rfl

lemma lines_eq (P : Finset Point) :
    KyOrchard.lines P = (spanned P).image carrier := by
  rw [spanned,image_image]
  apply image_congr
  rintro ⟨a,b⟩ h
  exact line_eq (mem_offDiag.mp h).2.2

lemma lines_of_size_eq (P : Finset Point) (k : ℕ) :
    KyOrchard.linesOfSize P k = (rich P k).image carrier := by
  rw [KyOrchard.linesOfSize,lines_eq,filter_image]
  rfl

lemma count_eq (P : Finset Point) (k : ℕ) : (KyOrchard.linesOfSize P k).card = N P k := by
  rw [lines_of_size_eq,card_image_of_injective _ carrier_injective]
  rfl

lemma triples_eq (P : Finset Point) : KyOrchard.triples P = N P 3 :=
  count_eq P 3

lemma formula_eq {n : ℕ} (hn : 3 ≤ n) : KyOrchard.formula n = orchardNumber n := by
  unfold KyOrchard.formula orchardNumber
  rw [show (n : ℤ) - 3 = ↑(n-3 : ℕ) by omega]
  norm_cast

/-- Equality of the full set of attainable counts, before maximizing. -/
lemma attainable_eq (n : ℕ) :
    KyOrchard.attainable n = {t | ∃ P : Finset Point, P.card = n ∧ N P 3 = t} := by
  ext t
  simp only [KyOrchard.attainable,Set.mem_ofPred_eq,triples_eq]

/-- The geometric inequalities for the very same arrangement. In particular,
both estimates use the same defect count D and the same total charge J. -/
theorem strip_bounds {P : Finset Point} (hn : 875 ≤ P.card) (hu : P.card < 986)
    (ht : orchardNumber P.card < N P 3) :
    ∃ H D J : ℤ, 0 ≤ H ∧ 0 ≤ J ∧ D ≤ (P.card : ℤ) - 4 ∧
      J + 288 + 90*H ≤ 90*D ∧
      128*((P.card : ℤ)-H)*((P.card : ℤ)-1) + 2122*D ≤ 1277*J := by
  have bad : KyOrchard.Violates P := by
    unfold KyOrchard.Violates
    rwa [triples_eq,formula_eq (by omega)]
  obtain ⟨c,hw,hcost⟩ := bad.rim_charge (by omega)
  have hd : (KyOrchard.defects P : ℤ) ≤ (P.card : ℤ) - 4 := by
    have h := bad.budget
    split at h <;> omega
  have hl := c.line37 bad hn hu (by omega)
  have hp := c.reverse_price (bad.spans (by omega)) (by omega) hw
    KyOrchard.RealRows.quote875_checks hl
    (fun _ hf hg => c.smooth101 bad (by omega) hl (by omega) hf hg)
  let H := (KyOrchard.RealRows.highPoints P).card
  let J := KyOrchardLosses.total c.system.pivots KyOrchardTail.Pivot.charge
  refine ⟨H,KyOrchard.defects P,J,by positivity,?_,hd,?_,?_⟩
  · unfold J
    rw [c.system.total_charge]
    exact sum_nonneg fun p _ => c.system.charge_nonneg p
  · unfold H J
    omega
  · change 8 * (((P.card : ℤ)-H)*(((P.card : ℤ)-1)*16)) +
      1061*(2*(KyOrchard.defects P : ℤ)) ≤ 1277*J at hp
    linarith only [hp]

/-- Explicit surplus after eliminating the two linear budgets. The bound is
sharp for the numerical inputs n = 875, H = 0, D = 871, J = 78102. -/
theorem margin {n H D J : ℤ} (hn : 875 ≤ n) (hj : 0 ≤ J)
    (hd : D ≤ n - 4) (hb : J + 288 + 90*H ≤ 90*D) :
    1277*J + 8 + 3058*H + 88*(n-875) ≤ 128*(n-H)*(n-1) + 2122*D := by
  have h : 8 ≤ n-H := by omega
  have hx := mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr h)
  linarith only [hd,hb,hx]

theorem boundary :
    (128 : ℤ)*875*874 + 2122*871 = 1277*(90*871-288) + 8 := by decide

/-- The real upper bound, including the geometric construction of the strips. -/
theorem upper (P : Finset Point) (hn : 875 ≤ P.card) : N P 3 ≤ orchardNumber P.card := by
  rcases lt_or_ge P.card 986 with hu | hu
  · by_contra! ht
    obtain ⟨H,D,J,hh,hj,hd,hb,hp⟩ := strip_bounds hn hu ht
    have h := margin (by omega : 875 ≤ (P.card : ℤ)) hj hd hb
    omega
  · rw [← triples_eq,← formula_eq (by omega : 3 ≤ P.card)]
    exact KyOrchard.upper_from_986 P.card hu P rfl

/-- Transport both attainment and maximality across the same equivalence. -/
theorem maximum (n : ℕ) (hn : 875 ≤ n) :
    IsGreatest {t | ∃ P : Finset Point, P.card = n ∧ N P 3 = t} (orchardNumber n) := by
  rw [← attainable_eq,← formula_eq (by omega : 3 ≤ n)]
  exact KyOrchard.maximum_from_875 n hn

end Orchard.Port875
