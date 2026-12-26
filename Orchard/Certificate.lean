module

public import Orchard.Algebraic
public import Orchard.Threshold

/-! A list of homogeneous coordinates and a list of triples suffice for a
lower bound. Rows are certified against every column, including nonmembers. -/
@[expose] public section
namespace Orchard.Cert
open Finset
variable {n m : ℕ}
abbrev Triple (n : ℕ) := Fin n × Fin n × Fin n
def has (l : Triple n) (p : Fin n) : Bool := p == l.1 || p == l.2.1 || p == l.2.2

structure Checks (r : Root) (v : Fin n → Vec) (L : Fin m → Triple n) : Prop where
  den : ∀ i, test r ((v i).2.2.1,(v i).2.2.2,0,0) false = true
  order : ∀ j, (L j).1 < (L j).2.1 ∧ (L j).2.1 < (L j).2.2
  columns : ∀ i k, i ≠ k → ∃ j, has (L j) i ≠ has (L j) k
  rows : ∀ j k, j ≠ k → ∃ i, has (L j) i ≠ has (L k) i
  incidence : ∀ j i, test r (det (v (L j).1) (v (L j).2.1) (v i)) (has (L j) i) = true

noncomputable section
open scoped Classical
variable {r : Root} {v : Fin n → Vec} {L : Fin m → Triple n} {t : ℝ}

theorem Checks.realize (h : Checks r v L) (hr : Valid r t) :
    ∃ P : Finset Point, P.card = n ∧ m ≤ N P 3 := by
  let f := fun i => point (v i) t
  let P := univ.image f
  have hd (i) : lin (v i).2.2 t ≠ 0 := by
    have hi := test_spec hr (h.den i)
    simpa [lin,poly] using hi
  have hit (j i) : area (f (L j).1) (f (L j).2.1) (f i) = 0 ↔ has (L j) i = true :=
    (area_spec (hd _) (hd _) (hd _)).trans (test_spec hr (h.incidence j i))
  have inj : Function.Injective f := by
    intro i k e
    by_contra he
    obtain ⟨j,hj⟩ := h.columns i k he
    have hi := hit j i
    rw [e,hit] at hi
    exact hj (Bool.eq_iff_iff.mpr hi.symm)
  let l := fun j => joinPair (f (L j).1,f (L j).2.1)
  have mem (i) : f i ∈ P := mem_image_of_mem _ (mem_univ _)
  have spec (j i) : f i ∈ l j ↔ has (L j) i = true :=
    (mem_iff_area (inj.ne (h.order j).1.ne)).trans (hit j i)
  have distinct : Function.Injective l := by
    intro j k e
    by_contra he
    obtain ⟨i,hi⟩ := h.rows j k he
    apply hi
    apply Bool.eq_iff_iff.mpr
    rw [← spec,← spec,e]
  have row (j) : l j ∈ rich P 3 := by
    obtain ⟨a,b⟩ := h.order j
    refine mem_rich.mpr ⟨join_mem (mem _) (mem _) (inj.ne a.ne),?_⟩
    have hs : onLine P (l j) = ({(L j).1,(L j).2.1,(L j).2.2} : Finset (Fin n)).image f := by
      ext x
      rw [mem_onLine]
      constructor
      · rintro ⟨hx,hl⟩
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact mem_image_of_mem _ (by simpa [has,or_assoc] using (spec j i).mp hl)
      · intro hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        exact ⟨mem i,(spec j i).mpr (by simpa [has,or_assoc] using hi)⟩
    rw [hs,card_image_of_injective _ inj]
    simp [a.ne,b.ne,(a.trans b).ne]
  refine ⟨P,by rw [show P = univ.image f from rfl,card_image_of_injective _ inj,
    card_univ,Fintype.card_fin],?_⟩
  have hb := card_le_card_of_injOn l (s := univ) (t := rich P 3) (fun j _ => row j) distinct.injOn
  rwa [card_univ,Fintype.card_fin] at hb

end
end Orchard.Cert
