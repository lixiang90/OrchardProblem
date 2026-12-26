module

public import Orchard.Eliminate

/-! Cubic intersection via elimination with multiplicities. Two points over
one abscissa use a double root. A common point at infinity lowers the degree. -/
@[expose] public section
noncomputable section
namespace Orchard
open Finset Polynomial
open scoped Classical
namespace WS
variable {F G : CubicForm} {W : Curve}

lemma scale_equation (W : Curve) (u : Hom) (t : ℝ) :
    equation W (t • u) = t^3 * equation W u := by
  simp [equation]
  ring

lemma dense_z {f g : Hom → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x y z : ℝ, z ≠ 0 → f (x,y,z) = g (x,y,z)) : ∀ u, f u = g u := by
  rintro ⟨x,y,z⟩
  have he : (fun t => f (x,y,t)) = fun t => g (x,y,t) := by
    apply Continuous.ext_on (dense_compl_singleton 0) (by fun_prop) (by fun_prop)
    exact fun t ht => h x y t ht
  exact congrFun he z

lemma Rem.proportional (D : Rem W G) (he : elim W D.a D.b = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ u, G.eval u = c * equation W u := by
  obtain ⟨ha,hb⟩ := elim_eq_zero he
  have hh (x y : ℝ) : G.eval (aff x y) = (D.r*x+D.s*y+D.t)*equation W (aff x y) := by
    simpa [ha,hb] using D.eq x y
  have hG := eval_cont G
  have hW : Continuous (equation W) := by unfold equation; fun_prop
  have h (u : Hom) : u.2.2*G.eval u = (D.r*u.1+D.s*u.2.1+D.t*u.2.2)*equation W u := by
    refine dense_z (f := fun p => p.2.2*G.eval p)
      (g := fun p => (D.r*p.1+D.s*p.2.1+D.t*p.2.2)*equation W p)
      (by fun_prop) (by fun_prop) ?_ u
    intro x y z hz
    have e : (x,y,z) = z • aff (x/z) (y/z) := by ext <;> simp [aff] <;> field_simp
    dsimp only
    rw [e,eval_smul,hh,scale_equation]
    field_simp
  have hr : D.r = 0 := by simpa [equation] using (h (1,0,0)).symm
  have hs : D.s = 0 := by simpa [equation,hr] using (h (1,1,0)).symm
  have heq : ∀ p, G.eval p = D.t * equation W p := by
    refine dense_z hG (continuous_const.mul hW) ?_
    intro x y z hz
    apply mul_left_cancel₀ hz
    simpa [hr,hs,mul_left_comm,mul_assoc,mul_comm] using h (x,y,z)
  refine ⟨D.t,?_,heq⟩
  intro e
  obtain ⟨u,hu⟩ := G.nonzero
  exact hu ((heq u).trans (by rw [e,zero_mul]))

lemma aff_scale (x y z : ℝ) (hz : z ≠ 0) :
    (x,y,z) = z • aff (x/z) (y/z) := by ext <;> simp [aff] <;> field_simp

def index (W : Curve) (p : Hom) : Option (ℝ × Bool) :=
  if p.2.2 = 0 then none
  else some (p.1/p.2.2,decide (0 ≤ p.2.1/p.2.2-W.negY (p.1/p.2.2) (p.2.1/p.2.2)))

lemma index_unique {p q : Hom} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : equation W p = 0) (h' : equation W q = 0) (e : index W p = index W q) :
    samePoint p q := by
  rcases p with ⟨x,y,z⟩
  rcases q with ⟨u,v,w⟩
  by_cases hz : z = 0
  · subst z
    have hw : w = 0 := by by_contra hn; simp [index,hn] at e
    subst w
    have hx : x = 0 := by simpa [equation] using h
    have hu : u = 0 := by simpa [equation] using h'
    subst x
    subst u
    simp at hp hq
    exact ⟨y/v,div_ne_zero hp hq,by simp [div_mul_cancel₀ _ hq]⟩
  have hw : w ≠ 0 := by intro he; simp [he,index,hz] at e
  simp only [index,ite_eq_right hz,ite_eq_right hw,Option.some.injEq,Prod.mk.injEq,decide_eq_decide] at e
  obtain ⟨hx,hs⟩ := e
  rw [aff_scale _ _ _ hz,scale_equation] at h
  rw [aff_scale _ _ _ hw,scale_equation] at h'
  have h₁ := aff_eq.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 hz))
  have h₂ := aff_eq.mp ((mul_eq_zero.mp h').resolve_left (pow_ne_zero 3 hw))
  have hy : y/z = v/w := by
    rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁ h₂ hx with hy|hy
    · exact hy
    rw [hx] at hs
    unfold WeierstrassCurve.Affine.negY at hy hs
    rcases le_total 0 (y/z - (- (y/z) - W.a₁*(u/w)-W.a₃)) with h₃|h₃
    · linarith [hs.mp h₃]
    have h₄ := hs.mpr (by linarith)
    linarith
  refine ⟨z/w,div_ne_zero hz hw,?_⟩
  rw [aff_scale x y z hz,aff_scale u v w hw,smul_smul,div_mul_cancel₀ _ hw,hx,hy]

lemma elim_eight {a b : ℝ[X]} (ha : a.natDegree ≤ 4) (hb : b.natDegree ≤ 2) :
    (elim W a b).natDegree ≤ 8 := by
  have hl : (lin W).natDegree ≤ 1 := by unfold lin; compute_degree
  have ht : (2*a-lin W*b).natDegree ≤ 4 := by
    apply (natDegree_sub_le _ _).trans
    refine max_le ?_ ((natDegree_mul_le).trans (by omega))
    exact natDegree_mul_le.trans (by simpa)
  apply (natDegree_sub_le _ _).trans
  simp only [natDegree_pow,max_le_iff]
  exact ⟨by omega,natDegree_mul_le.trans (by rw [delta_deg,natDegree_pow]; omega)⟩

lemma elim_twice {a b : ℝ[X]} (hn : elim W a b ≠ 0) {t u v : ℝ} (ne : u ≠ v)
    (hu : a.eval t + b.eval t*u = 0) (hv : a.eval t + b.eval t*v = 0) :
    2 ≤ (elim W a b).roots.count t := by
  have eb : b.eval t = 0 := (mul_eq_zero.mp
    (show b.eval t * (u-v) = 0 by linarith)).resolve_right (sub_ne_zero.mpr ne)
  have ea : a.eval t = 0 := by simpa [eb] using hu
  have da : X - C t ∣ a := dvd_iff_isRoot.mpr ea
  have db : X - C t ∣ b := dvd_iff_isRoot.mpr eb
  rw [count_roots,le_rootMultiplicity_iff hn,elim]
  exact dvd_sub (pow_dvd_pow_of_dvd (dvd_sub (dvd_mul_of_dvd_right da _)
    (dvd_mul_of_dvd_right db _)) _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd db _) _)

lemma finite_fibres (D : Rem W G) (hn : elim W D.a D.b ≠ 0) (A : Finset Point)
    (x y : Point → ℝ) (hi : ∀ p ∈ A, ∀ q ∈ A, x p = x q → y p = y q → p = q)
    (hc : ∀ p ∈ A, equation W (aff (x p) (y p)) = 0)
    (hr : ∀ p ∈ A, D.a.eval (x p) + D.b.eval (x p) * y p = 0) :
    A.card ≤ (elim W D.a D.b).natDegree := by
  let R := (elim W D.a D.b).roots
  have hm : Set.MapsTo x (A : Set Point) R.toFinset := by
    intro p hp
    exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (elim_root (hc p hp) (hr p hp)))
  have hf (t : ℝ) (ht : t ∈ R.toFinset) :
      (A.filter fun p => x p = t).card ≤ R.count t := by
    let B := A.filter fun p => x p = t
    have hp : 0 < R.count t := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ht)
    by_cases hB : B.card ≤ 1
    · exact hB.trans hp
    obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (lt_of_not_ge hB)
    obtain ⟨ha,ep⟩ := mem_filter.mp hp
    obtain ⟨hb,eq⟩ := mem_filter.mp hq
    have en : y p ≠ y q := fun e => ne (hi p ha q hb (ep.trans eq.symm) e)
    have hu : 2 ≤ R.count t := elim_twice hn en (by rw [← ep]; exact hr p ha)
      (by rw [← eq]; exact hr q hb)
    have hs : B.card ≤ ({y p,W.negY t (y p)} : Finset ℝ).card := by
      apply card_le_card_of_injOn y
      · intro r h
        obtain ⟨ha',er⟩ := mem_filter.mp h
        have h₁ := aff_eq.mp (hc r ha')
        have h₂ := aff_eq.mp (hc p ha)
        rw [er] at h₁
        rw [ep] at h₂
        rw [mem_coe,mem_insert,mem_singleton]
        exact WeierstrassCurve.Affine.Y_eq_of_X_eq h₁ h₂ rfl
      intro r hr s hs e
      exact hi r (mem_filter.mp hr).1 s (mem_filter.mp hs).1
        ((mem_filter.mp hr).2.trans (mem_filter.mp hs).2.symm) e
    exact (hs.trans ((card_insert_le _ _).trans (by simp))).trans hu
  rw [card_eq_sum_card_fiberwise hm]
  apply (sum_le_sum hf).trans
  rw [Multiset.toFinset_sum_count_eq]
  exact card_roots' _

lemma all_fibres (D : Rem W G) (hn : elim W D.a D.b ≠ 0)
    (S : Finset Point) (p : Point → Hom) (hp : ∀ x, p x ≠ 0)
    (hi : ∀ x y, samePoint (p x) (p y) → x = y)
    (h : ∀ x ∈ S, equation W (p x) = 0) (hg : ∀ x ∈ S, G.eval (p x) = 0) :
    S.card ≤ 9 := by
  let A := S.filter fun i => (p i).2.2 ≠ 0
  let B := S.filter fun i => (p i).2.2 = 0
  let x := fun i => (p i).1 / (p i).2.2
  let y := fun i => (p i).2.1 / (p i).2.2
  have he (i) (ha : i ∈ A) : p i = (p i).2.2 • aff (x i) (y i) :=
    aff_scale _ _ _ (mem_filter.mp ha).2
  have hc (i) (ha : i ∈ A) : equation W (aff (x i) (y i)) = 0 := by
    have hh := h i (mem_filter.mp ha).1
    rw [he i ha,scale_equation] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (mem_filter.mp ha).2)
  have ht : A.card ≤ (elim W D.a D.b).natDegree := by
    apply finite_fibres D hn A x y _ hc
    · intro i ha
      have hh := hg i (mem_filter.mp ha).1
      rw [he i ha,eval_smul,D.eq,hc i ha,mul_zero,add_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (mem_filter.mp ha).2)
    intro i ha j hb hx hy
    apply hi
    refine ⟨(p i).2.2 / (p j).2.2,div_ne_zero (mem_filter.mp ha).2 (mem_filter.mp hb).2,?_⟩
    calc
      _ = (p i).2.2 • aff (x i) (y i) := he i ha
      _ = ((p i).2.2 / (p j).2.2) • ((p j).2.2 • aff (x j) (y j)) := by
        rw [smul_smul,div_mul_cancel₀ _ (mem_filter.mp hb).2,hx,hy]
      _ = _ := congrArg _ (he j hb).symm
  have hb (i) (hi : i ∈ B) : samePoint (p i) inf :=
    index_unique (hp i) (by simp [inf]) (h _ (mem_filter.mp hi).1) (by simp [equation,inf])
      (by simp [index,inf,(mem_filter.mp hi).2])
  have hu : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi' j hj
    exact hi _ _ (index_unique (hp i) (hp j) (h _ (mem_filter.mp hi').1)
      (h _ (mem_filter.mp hj).1) (by simp [index,(mem_filter.mp hi').2,(mem_filter.mp hj).2]))
  have hd : B.card + A.card = S.card := card_filter_add_card_filter_not (fun i => (p i).2.2 = 0)
  rcases B.eq_empty_or_nonempty with hz|⟨i,hi'⟩
  · rw [hz,card_empty] at hd
    have := elim_degrees (W := W) D.da D.db
    omega
  obtain ⟨s,hs,es⟩ := hb i hi'
  have hh := hg i (mem_filter.mp hi').1
  rw [es,eval_smul] at hh
  have := elim_eight (W := W) D.da (D.db_inf ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hs)))
  omega

end WS

open WS

/-- If a second cubic passes through a point off an irreducible cubic,
then the two have at most nine common affine points. -/
theorem cubic_intersection {F G : CubicForm} (hf : F.irred)
    {a : Point} (ha : F.eval (liftPt a) ≠ 0) (hg : G.eval (liftPt a) = 0)
    (P : Finset Point) : (onCubic (onCubic P F) G).card ≤ 9 := by
  obtain ⟨W,⟨N⟩⟩ := WS.normal_form hf
  let H := pullback G N.M
  obtain ⟨D⟩ := remainder W H
  let p := fun x => N.M.symm (liftPt x)
  have he (x) : F.eval (liftPt x) = N.scale*equation W (p x) := by
    rw [← N.eq]; simp [p]
  have he' (x) : H.eval (p x) = G.eval (liftPt x) := by
    change G.eval (N.M (N.M.symm (liftPt x))) = _
    rw [N.M.apply_symm_apply]
  have hn : elim W D.a D.b ≠ 0 := by
    intro e
    obtain ⟨c,hc,hh⟩ := D.proportional e
    rw [← he',hh] at hg
    exact ha ((he a).trans (by rw [(mul_eq_zero.mp hg).resolve_left hc,mul_zero]))
  let S := onCubic (onCubic P F) G
  have h : ∀ x ∈ S, equation W (p x) = 0 := by
    intro x hx
    have e := (mem_filter.mp (mem_filter.mp hx).1).2
    rw [he] at e
    exact (mul_eq_zero.mp e).resolve_left N.nz
  have hp (x) : p x ≠ 0 := by simpa [p] using lift_nonzero x
  apply all_fibres D hn S p hp _ h (fun x hx => (he' x).trans (mem_filter.mp hx).2)
  intro x y e
  obtain ⟨s,_,e⟩ := e
  unfold p at e
  rw [← map_smul] at e
  exact lift_cancel (N.M.symm.injective e)

end Orchard
