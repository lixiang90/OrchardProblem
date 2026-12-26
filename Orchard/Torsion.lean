module

public import Orchard.Polygon

/-! The two torsion estimates follow from Sylvester–Gallai and the chord
rule alone. This route does not require classifying real cubic groups. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Orchard

private def shear (a b : ℝ) : Hom ≃ₗ[ℝ] Hom where
  toFun u := (u.1,u.2.1,u.2.2-a*u.1-b*u.2.1)
  invFun u := (u.1,u.2.1,u.2.2+a*u.1+b*u.2.1)
  left_inv u := by ext <;> simp; ring
  right_inv u := by ext <;> simp; ring
  map_add' u v := by ext <;> simp; ring
  map_smul' t u := by ext <;> simp; ring

/-- Every finite family of real projective points fits in one affine chart. -/
lemma finite_chart {ι : Type} (S : Finset ι) (u : ι → Hom) (hu : ∀ i ∈ S, u i ≠ 0) :
    ∃ (M : Hom ≃ₗ[ℝ] Hom) (f : ι → Point), ∀ i ∈ S, samePoint (M (liftPt (f i))) (u i) := by
  obtain ⟨b,hb⟩ := exists_notMem (S.image fun i => -(u i).2.2 / (u i).2.1)
  obtain ⟨a,ha⟩ := exists_notMem (S.image fun i => (-(u i).2.2-b*(u i).2.1) / (u i).1)
  let d := fun i => (u i).2.2+a*(u i).1+b*(u i).2.1
  have hn : ∀ i ∈ S, d i ≠ 0 := by
    intro i hi he
    unfold d at he
    by_cases hx : (u i).1 = 0
    · by_cases hy : (u i).2.1 = 0
      · apply hu i hi
        rw [hx,hy] at he
        exact Prod.ext hx (Prod.ext hy (by simpa using he))
      apply hb
      rw [hx] at he
      exact mem_image.mpr ⟨i,hi,(div_eq_iff hy).mpr (by linarith)⟩
    apply ha
    exact mem_image.mpr ⟨i,hi,(div_eq_iff hx).mpr (by linarith)⟩
  refine ⟨shear a b,fun i => ((u i).1 / d i,(u i).2.1 / d i),fun i hi =>
    ⟨(d i)⁻¹,inv_ne_zero (hn i hi),?_⟩⟩
  have he := hn i hi
  ext <;> simp [shear,liftPt] <;> field_simp; unfold d; ring

namespace GroupChart
variable {F : CubicForm} {G : Type} [AddCommGroup G] (D : GroupChart F G)
include D

/-- A Sylvester–Gallai configuration of smooth real cubic points is collinear. -/
lemma sg_limit (S : Finset G)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      third x y ∈ S ∧ third x y ≠ x ∧ third x y ≠ y) : S.card ≤ 3 := by
  obtain ⟨M,f,hf⟩ := finite_chart S D.rep (fun i _ => (D.points i).1)
  have hi : Set.InjOn f S := by
    intro x hx y hy he
    obtain ⟨a,ha,hx⟩ := hf x hx
    obtain ⟨b,hb,hy⟩ := hf y hy
    rw [he,hy] at hx
    apply D.unique
    exact ⟨a⁻¹*b,mul_ne_zero (inv_ne_zero ha) hb,by
      rw [mul_smul,hx,inv_smul_smul₀ ha]⟩
  let A := S.image f
  have hr : ∀ l ∈ spanned A, (onLine A l).card = 3 := by
    intro l hl
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hl
    obtain ⟨hp,hq,ne⟩ := mem_offDiag.mp hpq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    have n : x ≠ y := fun h => ne (congrArg f h)
    obtain ⟨hz,nx,ny⟩ := hs x hx y hy n
    have hmem : ∀ w ∈ S, w ≠ x → w ≠ y →
        (f w ∈ joinPair (f x,f y) ↔ w = third x y) := by
      intro w hw hwx hwy
      rw [map_spans M (hf _ hx) (hf _ hy) (hf _ hw)]
      exact D.chord _ _ _ n hwx hwy
    apply card_eq_three.mpr
    refine ⟨f x,f y,f (third x y),ne,fun e => nx (hi hz hx e.symm),
      fun e => ny (hi hz hy e.symm),?_⟩
    ext z
    simp only [mem_onLine,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hz',hl⟩
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz'
      by_cases e : w = x
      · exact Or.inl (congrArg f e)
      by_cases e' : w = y
      · exact Or.inr (Or.inl (congrArg f e'))
      exact Or.inr (Or.inr (congrArg f ((hmem _ hw e e').mp hl)))
    · rintro (rfl|rfl|rfl)
      · exact ⟨mem_image_of_mem f hx,left_mem_affineSpan_pair _ _ _⟩
      · exact ⟨mem_image_of_mem f hy,right_mem_affineSpan_pair _ _ _⟩
      · exact ⟨mem_image_of_mem f hz,(hmem _ hz nx ny).mpr rfl⟩
  by_contra! h
  have ha : A.card = S.card := card_image_of_injOn hi
  have hn : noncollinear A := ⟨by omega, fun l hl => by rw [hr l hl]; omega⟩
  obtain ⟨l,hl⟩ := card_pos.mp (sylvester_gallai hn)
  obtain ⟨hl,he⟩ := mem_rich.mp hl
  rw [hr l hl] at he
  omega

omit D in
private lemma enclose (S : Finset G) (p : G → Prop) (hp : ∀ x ∈ S, p x)
    (zero : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (neg : ∀ x, p x → p (-x)) (order : ∀ x, p x → third x x = 0 ∨ third x x = x) :
    ∃ T : Finset G, S ⊆ T ∧ 0 ∈ T ∧ (∀ x ∈ T, p x) ∧
      ∀ x ∈ T, ∀ y ∈ T, third x y ∈ T := by
  induction S using Finset.induction_on with
  | empty => exact ⟨{0},by simp,by simp,by simpa using zero,by simp [third]⟩
  | @insert a S _ ih =>
    have ha := hp a (mem_insert_self _ _)
    obtain ⟨T,ht,h₀,htp,htc⟩ := ih (fun x hx => hp x (mem_insert_of_mem hx))
    let U : Finset G := {0,a,-a}
    have hup : ∀ x ∈ U, p x := by
      simp only [U,mem_insert,mem_singleton]
      rintro x (rfl|rfl|rfl)
      · exact zero
      · exact ha
      · exact neg _ ha
    have huc : ∀ x ∈ U, ∀ y ∈ U, third x y ∈ U := by
      have hn : third (-a) (-a) = -(third a a) := by unfold third; abel
      have hx := order _ ha
      have hd : third a a ∈ U := by rcases hx with h|h <;> simp [h,U]
      have hd' : third (-a) (-a) ∈ U := by rcases hx with h|h <;> simp [hn,h,U]
      simp only [U,mem_insert,mem_singleton] at hd hd' ⊢
      rintro x (rfl|rfl|rfl) y (rfl|rfl|rfl)
      all_goals first | exact hd | exact hd' | simp [third]
    refine ⟨(T ×ˢ U).image (fun z => z.1 + z.2),?_,?_,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|h
      · exact mem_image.mpr ⟨(0,x),mem_product.mpr ⟨h₀,by simp [U]⟩,zero_add _⟩
      exact mem_image.mpr ⟨(x,0),mem_product.mpr ⟨ht h,by simp [U]⟩,add_zero _⟩
    · exact mem_image.mpr ⟨(0,0),mem_product.mpr ⟨h₀,by simp [U]⟩,add_zero _⟩
    · intro x hx
      obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hx
      obtain ⟨ha,hb⟩ := mem_product.mp h
      exact add a b (htp _ ha) (hup _ hb)
    · intro x hx y hy
      obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hx
      obtain ⟨⟨c,d⟩,h',rfl⟩ := mem_image.mp hy
      obtain ⟨ha,hb⟩ := mem_product.mp h
      obtain ⟨hc,hd⟩ := mem_product.mp h'
      refine mem_image.mpr ⟨(third a c,third b d),mem_product.mpr
        ⟨htc a ha c hc,huc b hb d hd⟩,?_⟩
      dsimp only [third]
      abel

omit D in
private lemma double_add (x y : G) : third (x+y) (x+y) = third x x + third y y := by
  unfold third
  abel

omit D in
private lemma double_neg (x : G) : third (-x) (-x) = -(third x x) := by
  unfold third
  abel

lemma three_bound (B : Finset G) : (flex B).card ≤ 3 := by
  obtain ⟨T,hs,_,ht,hc⟩ := enclose (flex B) (fun x => third x x = x)
    (fun _ hx => (mem_filter.mp hx).2) (by simp [third])
    (fun x y hx hy => by rw [double_add,hx,hy])
    (fun x hx => by rw [double_neg,hx]) (fun _ h => Or.inr h)
  apply (card_le_card hs).trans
  apply D.sg_limit
  intro x hx y hy hne
  refine ⟨hc x hx y hy,?_,?_⟩
  · rw [Ne,third_eq_left,ht x hx]
    exact hne
  · rw [Ne,third_eq_right,ht y hy]
    exact hne.symm

lemma two_bound (B : Finset G) (t : G) : (B.filter fun x => third x x = t).card ≤ 4 := by
  let S := B.filter fun x => third x x = t
  change S.card ≤ 4
  by_cases he : S.Nonempty
  · obtain ⟨g,hg⟩ := he
    let V := S.image (fun x => x-g)
    have hv : ∀ x ∈ V, third x x = 0 := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      rw [sub_eq_add_neg,double_add,double_neg,
        show third y y = t from (mem_filter.mp hy).2,
        show third g g = t from (mem_filter.mp hg).2,add_neg_cancel]
    obtain ⟨T,hs,h₀,ht,hc⟩ := enclose V (fun x => third x x = 0) hv (by simp [third])
      (fun x y hx hy => by rw [double_add,hx,hy,add_zero])
      (fun x hx => by rw [double_neg,hx,neg_zero]) (fun _ h => Or.inl h)
    have h : (T.erase 0).card ≤ 3 := by
      apply D.sg_limit
      intro x hx y hy hne
      obtain ⟨nx,hx⟩ := mem_erase.mp hx
      obtain ⟨ny,hy⟩ := mem_erase.mp hy
      refine ⟨mem_erase.mpr ⟨?_,hc x hx y hy⟩,?_,?_⟩
      · intro e
        exact hne (third_inj x ((ht x hx).trans e.symm))
      · rw [Ne,third_eq_left,ht x hx]
        exact ny.symm
      · rw [Ne,third_eq_right,ht y hy]
        exact nx.symm
    rw [card_erase_of_mem h₀] at h
    have hv' : V.card = S.card := card_image_of_injOn
      (fun x _ y _ he => sub_left_inj.mp he)
    have := card_le_card hs
    omega
  · simp [not_nonempty_iff_eq_empty.mp he]

theorem torsion (B : Finset G) : TorsionBounds B := ⟨D.two_bound B,D.three_bound B⟩

end GroupChart

/-- The group law of §2 with a real flex as origin. No group classification. -/
def CubicLaw : Prop :=
  ∀ F : CubicForm, F.irred → ∃ (G : Type) (_ : AddCommGroup G), Nonempty (GroupChart F G)

theorem CubicLaw.with_torsion (law : CubicLaw) : RealGroupLaw := by
  intro F hF
  obtain ⟨G,inst,⟨D⟩⟩ := law F hF
  exact ⟨G,inst,⟨D⟩,D.torsion⟩

theorem orchard_of_inputs (intermediate : IntermediateStructure) (law : CubicLaw) : OrchardFrom coarseThreshold :=
  orchard_from_classical_inputs intermediate law.with_torsion

theorem orchard_max_of_inputs (intermediate : IntermediateStructure) (law : CubicLaw)
    (n : ℕ) (hn : coarseThreshold ≤ n) :
    IsGreatest {t | ∃ P : Finset Point, P.card = n ∧ N P 3 = t} (orchardNumber n) :=
  exact_maximum intermediate (real_cubic_facts law.with_torsion) n hn

end Orchard
