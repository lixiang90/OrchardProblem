module

public import Orchard.DepthStrip

/-!
# Returning at the end of a strip

A single base at the endpoint fixes a direction along the first strip.
The first three columns then give eight entries of a Cayley–Bacharach
grid. A fourth column supplies the tenth point needed for transfer.
-/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
open KyOrchard KyOrchard.RealRows
open KyOrchard.Dual (Spans)
open KyOrchardPlane (Form)

namespace Orchard.Edge

variable {S : Finset Point} {p x : Point} {d e : Run} {F : Form ℝ}
  {G : Type*} [AddCommGroup G] {κ : G} {g : Point → G}

/-- Reverse the order of columns without interchanging the two partners. -/
def rev (d : Run) : Run :=
  ⟨d.m,fun i => d.q (d.m-1-i),fun i => d.r (d.m-1-i),d.v,d.u⟩

private lemma outer_rev {q r : ℕ → Point} {m i : ℕ} (hi : i+4 < m)
    (h : Run.Outer S q r (m-5-i)) :
    Run.Outer S (fun a => r (m-1-a)) (fun a => q (m-1-a)) i := by
  obtain ⟨w,h₀,h₁,h₂⟩ := h
  refine ⟨w,?_⟩
  simp only [Run.OuterAt]
  rw [show m-1-(i+2) = m-5-i+2 by omega, show m-1-i = m-5-i+4 by omega,
    show m-1-(i+3) = m-5-i+1 by omega, show m-1-(i+1) = m-5-i+3 by omega,
    show m-1-(i+4) = m-5-i by omega]
  exact ⟨h₂.swap_last,h₁.swap_last,h₀.swap_last⟩

lemma valid_rev (h : d.Valid S p) : (rev d).Valid S p where
  five := h.five
  central i hi := by
    change i < d.m at hi
    exact h.central (d.m-1-i) (by omega)
  distinct i j hi hj hij := by
    change i < d.m at hi
    change j < d.m at hj
    exact h.distinct (d.m-1-i) (d.m-1-j) (by omega) (by omega) (by omega)
  plus i hi := by
    change i+1 < d.m at hi
    have hh := (h.minus (d.m-1-(i+1)) (by omega)).swap_last
    rw [show d.m-1-(i+1)+1 = d.m-1-i by omega] at hh
    exact hh
  minus i hi := by
    change i+1 < d.m at hi
    have hh := (h.plus (d.m-1-(i+1)) (by omega)).swap_last
    rw [show d.m-1-(i+1)+1 = d.m-1-i by omega] at hh
    exact hh
  outer i hi := by
    change i+4 < d.m at hi
    exact (h.outer (d.m-5-i) (by omega)).symm.imp (outer_rev hi) (outer_rev hi)

lemma traced_rev (h : d.Traced S p) : (rev d).Traced S p := by
  intro i hi
  change i+1 < d.m at hi
  have hh := (h (d.m-1-(i+1)) (by omega)).symm
  rw [show d.m-1-(i+1)+1 = d.m-1-i by omega] at hh
  exact hh

lemma labelled_rev {W : Finset Point} (h : Labelled S W κ g p d) :
    Labelled S W κ g p (rev d) := by
  refine ⟨valid_rev h.valid,h.model,?_⟩
  intro y hy
  rcases mem_union.mp hy with hy|hy
  · rcases Run.partners_cases hy with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · change i < d.m at hi
      exact h.first (i := d.m-1-i) (by omega)
    change i < d.m at hi
    exact h.second (i := d.m-1-i) (by omega)
  simp only [rev,Run.rows,mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl|rfl
  exacts [h.pivot,h.down,h.up]

/-- Transfer from the grid and one further regular point. -/
private lemma transfer (he : e.Valid S x) (ht : e.Traced S x)
    (hf : F.full) (hl : F.noLine) (hx : ZeroAt F x) (hu : ZeroAt F e.u)
    (hv : ZeroAt F e.v) (hq : ZeroAt F (e.q 0)) (hq' : ZeroAt F (e.q 1))
    (hq'' : ZeroAt F (e.q 2)) (hr : ZeroAt F (e.r 0)) (hr' : ZeroAt F (e.r 1))
    (hr'' : ZeroAt F (e.r 2)) (hr₃ : ZeroAt F (e.r 3)) :
    e.region x ⊆ smoothSet S F := by
  have := he.five
  have hc : Interior S x (e.q 1) e 0 := ⟨he,ht,by omega,rfl⟩
  let A := insert (e.r 3) (e.hex x 0)
  have ha : 10 ≤ A.card := by
    unfold A
    rw [card_insert_of_notMem (hc.hex_excludes (k := 3)
      (by omega) (.inr (by decide))),hc.hex_card]
  have sub : A ⊆ e.region x := insert_subset (mem_union_left _
    (Run.r_mem (by omega))) hc.hex_subset
  have hs : Supports x A F := by
    refine ⟨hf,hx,?_⟩
    intro y hy
    simp only [A,mem_insert,Run.hex,List.mem_toFinset,List.mem_cons,List.not_mem_nil,
      or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [hr₃,hv,hq,hr',hr'',hx,hq'',hq',hr,hu]
  obtain ⟨B,hb,bu,bv⟩ := he.row_equation
  have hb' : Supports x A B := by
    refine ⟨hb.1,hb.2.1,?_⟩
    intro y hy
    rcases mem_union.mp (sub hy) with hy|hy
    · exact hb.2.2 _ hy
    simp only [Run.rows,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    exacts [hb.2.1,bu,bv]
  have hsub : A ⊆ S := by
    intro y hy
    rcases mem_union.mp (sub hy) with hy|hy
    · rcases Run.partners_cases hy with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
      exacts [(he.central i hi).q_mem,(he.central i hi).r_mem]
    simp only [Run.rows,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    exacts [(he.central 0 (by omega)).p_mem,(he.plus 0 (by omega)).p_mem,
      (he.minus 0 (by omega)).p_mem]
  exact he.row_smooth ⟨hf,hx,fun _ hy => hs.transfer hl hsub ha hb' (hb.2.2 _ hy)⟩ hl


/-- The endpoint points in the increasing direction of the old columns.
With just three columns ahead, the gap must exclude a collision. -/
private lemma directed (h : Labelled S (smoothSet S F) κ g p d)
    (hf : F.full) (hl : F.noLine) {i : ℕ} (hi : 0 < i) (hj : i+3 < d.m)
    (hmiss : i+4 = d.m → g p + 2 • d.delta p g ≠ g (d.r (i+3)))
    (he : e.Valid S (d.q i)) (ht : e.Traced S (d.q i))
    (hp : e.q 0 = p) (hr : e.r 1 = d.r (i+1)) :
    e.region (d.q i) ⊆ smoothSet S F ∧ e.delta (d.q i) g = d.delta p g := by
  have hn := he.five
  have hz {y} (hy : y ∈ smoothSet S F) : ZeroAt F y := (mem_smoothSet.mp hy).2.1
  have hr₀ : e.r 0 = d.r i := by
    have hc := (he.central 0 (by omega)).swap
    rw [hp] at hc
    exact hc.unique (h.valid.central i (by omega))
  have hq₁ : e.q 1 = d.v := by
    have hc := (he.central 1 (by omega)).swap_last
    rw [hr] at hc
    exact hc.unique (h.valid.minus i (by omega)).swap_last.swap.swap_last
  have hv : e.v = d.q (i+1) := by
    have hc := (he.minus 0 (by omega)).swap_last.swap.swap_last
    rw [hr,hp] at hc
    exact hc.unique (h.valid.central (i+1) (by omega)).swap_last
  have hu : e.u = d.q (i-1) := by
    have hc := (he.plus 0 (by omega)).swap.swap_last
    rw [hr₀,hq₁] at hc
    have ha := h.valid.minus (i-1) (by omega)
    rw [Nat.sub_add_cancel hi] at ha
    exact hc.unique ha
  have hδ : e.delta (d.q i) g = d.delta p g := by
    have heq := h.first_step (i := i-1) (by omega)
    rw [Nat.sub_add_cancel hi] at heq
    rw [Run.delta,hu,heq]
    abel
  have hr₂ : e.r 2 = d.r (i+2) := by
    have hc := (he.minus 1 (by omega)).swap_last.swap
    rw [hv,hq₁] at hc
    exact hc.unique (h.valid.minus (i+1) (by omega)).swap_last
  have hx := hz (h.first (i := i) (by omega))
  have hu' : ZeroAt F e.u := hu.symm ▸ hz (h.first (by omega))
  have hv' : ZeroAt F e.v := hv.symm ▸ hz (h.first (by omega))
  have hq : ZeroAt F (e.q 0) := hp.symm ▸ hz h.pivot
  have hq' : ZeroAt F (e.q 1) := hq₁.symm ▸ hz h.down
  have hr' : ZeroAt F (e.r 0) := hr₀.symm ▸ hz (h.second (by omega))
  have hr₁ : ZeroAt F (e.r 1) := hr.symm ▸ hz (h.second (by omega))
  have hr'₂ : e.r 2 ∈ smoothSet S F := hr₂.symm ▸ h.second (by omega)
  have hq₂ := (he.middle 0 (by omega)).add_q hv' hx hu' hq hq' hr' hr₁ (hz hr'₂)
  have hq₂' := (he.central 2 (by omega)).swap.smooth_first hl hq₂ hx (hz hr'₂)
  have hc₀ := (h.valid.central i (by omega)).sum h.model h.pivot (h.first (by omega))
    (h.second (by omega))
  have hc₂ := (he.central 2 (by omega)).sum h.model (h.first (by omega)) hq₂' hr'₂
  have hlabel : g (e.q 2) = g p + 2 • d.delta p g := by
    apply add_left_cancel (a := g (d.q i))
    apply add_right_cancel (b := g (e.r 2))
    rw [hc₂,← hc₀,hr₂,h.second_translate (by omega)]
    abel
  have hthird := h.second (i := i+3) (by omega)
  have hne : d.r (i+3) ≠ e.q 2 := by
    intro heq
    have hh := (congrArg g heq).trans hlabel
    rw [h.second_translate (by omega)] at hh
    by_cases edge : i+4 = d.m
    · exact hmiss edge (by rw [h.second_translate (by omega),hh])
    have hj' : i+4 < d.m := by omega
    have hid : g (d.r (i+4)) = g d.v := by
      have hz' : g p + d.delta p g = g d.v := by
        rw [← sub_neg_eq_add,← h.flip_delta,Run.delta]
        change g p - (g p - g d.v) = g d.v
        abel
      rw [h.second_translate (by omega),← hz']
      calc
        _ = g (d.r i) - 3 • d.delta p g - 2 • d.delta p g + d.delta p g := by abel
        _ = _ := by rw [hh]; abel
    have eq := h.model.inj (h.second hj') h.down hid
    exact (h.valid.row_separation hj').2 (by rw [eq]; simp [Run.rows])
  have hev : e.v ∈ smoothSet S F := hv.symm ▸ h.first (by omega)
  have hneq : d.r (i+3) ≠ e.v := by
    rw [hv]
    exact (h.valid.qr_ne (by omega) (by omega)).symm
  have hr₃ : d.r (i+3) = e.r 3 := by
    have hreg := (he.minus 2 (by omega)).swap_last
    have hcol : d.r (i+3) ∈ line e.v (e.q 2) := by
      apply (h.model.rule hev hq₂' hthird hreg.pq hneq hne).mpr
      rw [hv,h.first_step (by omega),hlabel,h.second_translate (by omega),← hc₀]
      abel
    exact ((hreg.mem_iff (mem_smoothSet.mp hthird).1).mp hcol).resolve_left hneq
      |>.resolve_left hne
  exact ⟨transfer he ht hf hl hx hu' hv' hq hq' hq₂ hr' hr₁ (hz hr'₂)
    (hr₃ ▸ hz hthird),hδ⟩

theorem endpoint (h : Labelled S (smoothSet S F) κ g p d) (ht : d.Traced S p)
    (hs : Spans S) (hf : F.full) (hl : F.noLine) {i : ℕ} (hi : 3 ≤ i) (hj : i+3 < d.m)
    (hplus : i+4 = d.m → g p + 2 • d.delta p g ∉ d.partners.image g)
    (hminus : i = 3 → g p + 2 • d.flip.delta p g ∉ d.partners.image g)
    (he : e.Valid S (d.q i)) (he' : e.Traced S (d.q i)) (hp : e.q 0 = p) :
    e.region (d.q i) ⊆ smoothSet S F ∧
      (e.delta (d.q i) g = d.delta p g ∨ e.delta (d.q i) g = -d.delta p g) := by
  have hd : Interior S p (d.q i) d (i-1) := ⟨h.valid,ht,by omega,congrArg d.q (by omega)⟩
  have hn := he.five
  have hb := (he' 0 (by omega)).2.swap
  rw [hp] at hb
  rcases hd.bases hs hb with hb|hb
  · let j := d.m-1-i
    have heq : (rev d).q j = d.q i := by simp only [rev,j]; congr 1; omega
    have hr : e.r 1 = (rev d).r (j+1) := by
      simp only [rev,j]
      rw [hb,show d.m-1-(d.m-1-i+1) = i-1 by omega]
    have avoid : j+4 = (rev d).m → g p + 2 • (rev d).delta p g ≠ g ((rev d).r (j+3)) := by
      intro hb' hcol
      change j+4 = d.m at hb'
      apply hminus (by unfold j at hb'; omega)
      change g p + 2 • (rev d).delta p g ∈ d.partners.image g
      rw [hcol]
      exact mem_image_of_mem _ (Run.r_mem (i := d.m-1-(j+3)) (by omega))
    have hh := directed (labelled_rev h) hf hl (i := j) (by unfold j; omega)
      (by change j+3 < d.m; unfold j; omega) avoid (by rwa [heq]) (by rwa [heq]) hp hr
    rw [heq] at hh
    exact ⟨hh.1,.inr (hh.2.trans h.flip_delta)⟩
  rw [show i-1+2 = i+1 by omega] at hb
  have hh := directed h hf hl (by omega) hj (by
    intro heq hcol
    apply hplus heq
    rw [hcol]
    exact mem_image_of_mem _ (Run.r_mem hj)) he he' hp hb
  exact ⟨hh.1,.inl hh.2⟩

end Orchard.Edge
