module

public import Orchard.EndGeometry

/-!
# Returning at the end of a strip

A single base at the endpoint fixes a direction along the first strip.
The first three columns then give eight entries of a Cayley–Bacharach
grid. The outer witness of the returning run can supply the tenth
point even when the first strip ends after two more columns.
-/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
open KyOrchard KyOrchard.RealRows
open KyOrchard.Dual (Spans)
open KyOrchardPlane (Form)

namespace Orchard.Outer

variable {S : Finset Point} {p x : Point} {d e : Run} {F : Form ℝ}
  {G : Type*} [AddCommGroup G] {κ : G} {g : Point → G}

open Orchard.Edge (rev labelled_rev)

/-- Transfer from the grid and one further regular point. -/
private lemma transferTen (he : e.Valid S x) (ht : e.Traced S x)
    (hf : F.full) (hl : F.noLine) (hx : ZeroAt F x) (hu : ZeroAt F e.u)
    (hv : ZeroAt F e.v) (hq : ZeroAt F (e.q 0)) (hq' : ZeroAt F (e.q 1))
    (hq'' : ZeroAt F (e.q 2)) (hr : ZeroAt F (e.r 0)) (hr' : ZeroAt F (e.r 1))
    (hr'' : ZeroAt F (e.r 2)) {w : Point} (hw : w ∈ S) (hsep : w ∉ e.hex x 0)
    (hz : ZeroAt F w) (hb : ∃ B : Form ℝ, Supports x e.partners B ∧
      ZeroAt B e.u ∧ ZeroAt B e.v ∧ ZeroAt B w) :
    e.region x ⊆ smoothSet S F := by
  have := he.five
  have hc : Interior S x (e.q 1) e 0 := ⟨he,ht,by omega,rfl⟩
  let A := insert w (e.hex x 0)
  have ha : 10 ≤ A.card := by
    unfold A
    rw [card_insert_of_notMem hsep,hc.hex_card]
  have hs : Supports x A F := by
    refine ⟨hf,hx,?_⟩
    intro y hy
    simp only [A,mem_insert,Run.hex,List.mem_toFinset,List.mem_cons,List.not_mem_nil,
      or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [hz,hv,hq,hr',hr'',hx,hq'',hq',hr,hu]
  obtain ⟨B,hb,bu,bv,bw⟩ := hb
  have hb' : Supports x A B := by
    refine ⟨hb.1,hb.2.1,?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact bw
    rcases mem_union.mp (hc.hex_subset hy) with hy|hy
    · exact hb.2.2 _ hy
    simp only [Run.rows,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    exacts [hb.2.1,bu,bv]
  have hsub : A ⊆ S := by
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact hw
    rcases mem_union.mp (hc.hex_subset hy) with hy|hy
    · rcases Run.partners_cases hy with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
      exacts [(he.central i hi).q_mem,(he.central i hi).r_mem]
    simp only [Run.rows,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    exacts [(he.central 0 (by omega)).p_mem,(he.plus 0 (by omega)).p_mem,
      (he.minus 0 (by omega)).p_mem]
  exact he.row_smooth ⟨hf,hx,fun _ hy => hs.transfer hl hsub ha hb' (hb.2.2 _ hy)⟩ hl


/-- The endpoint points in the increasing direction of the old columns.
Use the outer witness near the far end of the original strip. -/
private lemma directed (h : Labelled S (smoothSet S F) κ g p d)
    (hf : F.full) (hl : F.noLine) (hm : 7 ≤ d.m)
    {i : ℕ} (hi : 2 ≤ i) (hj : i+2 < d.m)
    (he : e.Valid S (d.q i)) (ht : e.Traced S (d.q i))
    (hp : e.q 0 = p) (hr : e.r 1 = d.r (i+1)) :
    e.region (d.q i) ⊆ smoothSet S F ∧ e.delta (d.q i) g = d.delta p g := by
  have hn := he.five
  have hi₁ : 1 ≤ i := by omega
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
    rw [Nat.sub_add_cancel hi₁] at ha
    exact hc.unique ha
  have hδ : e.delta (d.q i) g = d.delta p g := by
    have heq := h.first_step (i := i-1) (by omega)
    rw [Nat.sub_add_cancel hi₁] at heq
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
  refine ⟨?_,hδ⟩
  have finish := @transferTen S (d.q i) e F he ht hf hl hx hu' hv' hq hq' hq₂ hr' hr₁ (hz hr'₂)
  by_cases hj' : i+4 < d.m
  · have hc : Interior S (d.q i) (e.q 1) e 0 := ⟨he,ht,by omega,rfl⟩
    have hthird := h.second (i := i+3) (by omega)
    have hne : d.r (i+3) ≠ e.q 2 := by
      intro heq
      have hh := (congrArg g heq).trans hlabel
      rw [h.second_translate (by omega)] at hh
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
    refine finish (he.central 3 (by omega)).r_mem
      (hc.hex_excludes (k := 3) (by omega) (.inr (by decide))) (hr₃ ▸ hz hthird) ?_
    obtain ⟨B,hb,bu,bv⟩ := he.row_equation
    exact ⟨B,hb,bu,bv,hb.2.2 _ (Run.r_mem (by omega))⟩
  have hi' : 3 ≤ i := by omega
  -- A collision with q₂ would put the preceding partner on a row.
  have avoid {a : ℕ} (ha : a < d.m) (ha₁ : 1 ≤ a) : d.q a ≠ e.q 2 := by
    intro heq
    have hh := h.first_step (i := a-1) (by omega)
    rw [Nat.sub_add_cancel ha₁,heq,hlabel] at hh
    have hid : g (d.q (a-1)) = g d.v := by
      apply add_right_cancel (b := d.delta p g)
      rw [← hh]
      have hv' : g p + d.delta p g = g d.v := by
        rw [← sub_neg_eq_add,← h.flip_delta,Run.delta]
        change g p - (g p - g d.v) = g d.v
        abel
      rw [← hv']
      abel
    have eq := h.model.inj (h.first (i := a-1) (by omega)) h.down hid
    exact (h.valid.row_separation (i := a-1) (by omega)).1 (by rw [eq]; simp [Run.rows])
  have sep {a : ℕ} (ha : a < d.m) (hs : a+2 = i ∨ i+2 = a) :
      d.q a ∉ e.hex (d.q i) 0 := by
    have row := (h.valid.row_separation ha).1
    simp only [Run.rows,mem_insert,mem_singleton] at row
    simp only [Run.hex,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false,
      hv,hp,hr,hr₂,hq₁,hr₀,hu]
    rintro (e₁|e₁|e₁|e₁|e₁|e₁|e₁|e₁|e₁)
    · exact h.valid.q_ne ha (by omega) (by omega) e₁
    · exact row (.inl e₁)
    · exact h.valid.qr_ne ha (by omega) e₁
    · exact h.valid.qr_ne ha (by omega) e₁
    · exact h.valid.q_ne ha (by omega) (by omega) e₁
    · exact avoid ha (by omega) e₁
    · exact row (.inr (.inr e₁))
    · exact h.valid.qr_ne ha (by omega) e₁
    · exact h.valid.q_ne ha (by omega) (by omega) e₁
  rcases he.outer 0 (by omega) with ⟨w,hw⟩|⟨w,hw⟩
  · have hreg : Regular S (e.q 2) (e.r 0) w := hw.1.swap.swap_last
    rw [hr₀] at hreg
    have hwt := h.first (i := i-2) (by omega)
    have hne := avoid (a := i-2) (by omega) (by omega)
    have hnr := h.valid.qr_ne (i := i-2) (j := i) (by omega) (by omega)
    have hcol : d.q (i-2) ∈ line (e.q 2) (d.r i) := by
      apply (h.model.rule hq₂' (h.second (by omega)) hwt hreg.pq hne hnr).mpr
      have ht' := h.first_translate (i := i-2) (t := 2) (by omega)
      rw [Nat.sub_add_cancel hi] at ht'
      rw [hlabel,← hc₀,ht']
      abel
    have heq := ((hreg.mem_iff (mem_smoothSet.mp hwt).1).mp hcol).resolve_left hne
      |>.resolve_left hnr
    subst w
    exact finish hw.1.p_mem (sep (by omega) (.inl (by omega))) (hz hwt) (he.single_equation hw)
  have hreg : Regular S (e.q 0) (e.r 2) w := hw.1.swap_last.swap.swap_last
  rw [hp,hr₂] at hreg
  have heq := hreg.unique (h.valid.central (i+2) hj).swap_last
  subst w
  obtain ⟨B,hb,bu,bv,bw⟩ := he.flip.single_equation hw
  rw [Run.partners_flip] at hb
  exact finish hw.1.p_mem (sep hj (.inr rfl)) (hz (h.first hj)) ⟨B,hb,bv,bu,bw⟩

theorem endpoint (h : Labelled S (smoothSet S F) κ g p d) (ht : d.Traced S p)
    (hs : Spans S) (hf : F.full) (hl : F.noLine) (hm : 7 ≤ d.m)
    {i : ℕ} (hi : 2 ≤ i) (hj : i+2 < d.m)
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
    have hh := directed (labelled_rev h) hf hl hm (i := j) (by unfold j; omega)
      (by change j+2 < d.m; unfold j; omega) (by rwa [heq]) (by rwa [heq]) hp hr
    rw [heq] at hh
    exact ⟨hh.1,.inr (hh.2.trans h.flip_delta)⟩
  rw [show i-1+2 = i+1 by omega] at hb
  have hh := directed h hf hl hm hi hj he he' hp hb
  exact ⟨hh.1,.inl hh.2⟩

end Orchard.Outer
