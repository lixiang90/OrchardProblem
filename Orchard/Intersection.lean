module

public import Orchard.Eliminate

/-! A weak, fully effective intersection estimate, sufficient here.
The count overestimates by allowing two points for every projected root. -/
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

lemma index_mem (D : Rem W G) {p : Hom} (h : equation W p = 0) (hg : G.eval p = 0)
    (hn : elim W D.a D.b ≠ 0) :
    index W p ∈ insertNone ((elim W D.a D.b).roots.toFinset ×ˢ (univ : Finset Bool)) := by
  rcases p with ⟨x,y,z⟩
  by_cases hz : z = 0
  · simp [index,hz]
  rw [aff_scale _ _ _ hz,scale_equation] at h
  rw [aff_scale _ _ _ hz,eval_smul,D.eq] at hg
  have hw := (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 hz)
  have hu := (mul_eq_zero.mp hg).resolve_left (pow_ne_zero 3 hz)
  rw [hw,mul_zero,add_zero] at hu
  simp [index,hz,hn,elim_root hw hu]

end WS

open WS

/-- If a second cubic passes through a point off an irreducible cubic,
then the two have at most 19 common affine points. -/
theorem cubic_intersection {F G : CubicForm} (hf : F.irred)
    {a : Point} (ha : F.eval (liftPt a) ≠ 0) (hg : G.eval (liftPt a) = 0)
    (P : Finset Point) : (onCubic (onCubic P F) G).card ≤ 19 := by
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
  let T := (elim W D.a D.b).roots.toFinset
  have hT : T.card ≤ 9 := (Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (elim_degrees D.da D.db))
  have hu : S.card ≤ (insertNone (T ×ˢ (univ : Finset Bool))).card := by
    apply card_le_card_of_injOn (fun x => index W (p x))
    · intro x hx
      exact index_mem D (h x hx) ((he' x).trans (mem_filter.mp hx).2) hn
    · intro x hx y hy hxy
      obtain ⟨s,_,e⟩ := index_unique (hp x) (hp y) (h x hx) (h y hy) hxy
      unfold p at e
      rw [← map_smul] at e
      exact lift_cancel (N.M.symm.injective e)
  rw [card_insertNone,card_product,card_univ,Fintype.card_bool] at hu
  change S.card ≤ 19
  omega

end Orchard
