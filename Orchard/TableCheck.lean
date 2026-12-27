module

public import Orchard.GapCheck

/-! Two elementary tests on full labelled incidence tables. The labels
are arbitrary. A nine-label witness selects the Pappus configuration. -/
@[expose] public section
namespace Orchard.Gaps.Cert
open Finset
open scoped Classical

abbrev Label := Fin 20

def has (t : ℕ) (i j k : Label) : Bool :=
  let a := min i.val (min j.val k.val)
  let c := max i.val (max j.val k.val)
  let b := i.val + j.val + k.val - a - c
  decide (a < b) && decide (b < c) && edge t a b c

def Triangles (t : ℕ) : Prop :=
  ∃ (P : Finset Point) (f : Label → Point), Function.Injective f ∧
    (∀ i j k, has t i j k → Row P (joinPair (f i,f j)) (f i) (f j) (f k)) ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → f k ∈ joinPair (f i,f j) → has t i j k)

def ptest (t : ℕ) (a b c x y z p q r : Label) : Bool :=
  has t a b c && has t x y z && has t b z r && has t x q c &&
  has t p a y && has t b x p && has t z q a && has t r c y &&
  (!has t p q r) && decide [a,b,c,x,y,z,p,q,r].Nodup

lemma row_ne {P : Finset Point} {L M : Flat} {a b c x y z : Point}
    (h : Row P L a b c) (g : Row P M x y z) (hx : a ≠ x) (hy : a ≠ y) (hz : a ≠ z) :
    L ≠ M := by
  rintro rfl
  have ha : a ∈ onLine P L := by rw [h.2]; simp
  rw [g.2] at ha
  simp [hx,hy,hz] at ha

lemma row_ne₂ {P : Finset Point} {L M : Flat} {a b c x y z : Point}
    (h : Row P L a b c) (g : Row P M x y z) (hx : b ≠ x) (hy : b ≠ y) (hz : b ≠ z) :
    L ≠ M :=
  row_ne (a := b) (b := a) (c := c) ⟨h.1,by rw [h.2,insert_comm]⟩ g hx hy hz

lemma outside_row {P : Finset Point} {L : Flat} {a b c r : Point}
    (h : Row P L a b c) (hr : r ∈ P) (ha : r ≠ a) (hb : r ≠ b) (hc : r ≠ c) :
    r ∉ L := by
  intro hin
  have h' := mem_onLine.mpr ⟨hr,hin⟩
  rw [h.2] at h'
  simp [ha,hb,hc] at h'

theorem ptest_sound {t : ℕ} {a b c x y z p q r : Label}
    (h : ptest t a b c x y z p q r) : ¬ Triangles t := by
  rintro ⟨P,f,hi,rows,closed⟩
  simp only [ptest,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hl,hm⟩,hA⟩,hB⟩,hC⟩,hD⟩,hE⟩,hF⟩,no⟩,nd⟩ := h
  have nd' := nd.map hi
  simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,
    List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at nd'
  have hL := rows _ _ _ hl
  have hM := rows _ _ _ hm
  have A := rows _ _ _ hA
  have B := rows _ _ _ hB
  have C := rows _ _ _ hC
  have D := rows _ _ _ hD
  have E := rows _ _ _ hE
  have F := rows _ _ _ hF
  have hr : f r ∈ P :=
    (mem_onLine.mp (show f r ∈ onLine P (joinPair (f r,f c)) by rw [F.2]; simp)).1
  have hne : ∀ i j : Label, f i ≠ f j → i ≠ j := fun _ _ n e => n (congrArg f e)
  have hpq : f p ≠ f q := by grind only
  have hpr : f p ≠ f r := by grind only
  have hqr : f q ≠ f r := by grind only
  apply Bool.false_ne_true
  rw [← no]
  apply closed _ _ _ (hne _ _ hpq) (hne _ _ hpr) (hne _ _ hqr)
  apply pappus_rows hL hM A B C D E F _ hpq (outside_row hL hr (by grind only) (by grind only) (by grind only))
    (outside_row hM hr (by grind only) (by grind only) (by grind only))
  exact ⟨⟨row_ne₂ A D (by grind only) (by grind only) (by grind only),
    row_ne A E (by grind only) (by grind only) (by grind only),row_ne A F (by grind only) (by grind only) (by grind only)⟩,
    ⟨row_ne₂ B D (by grind only) (by grind only) (by grind only),row_ne B E (by grind only) (by grind only) (by grind only),
      row_ne B F (by grind only) (by grind only) (by grind only)⟩,
    ⟨row_ne₂ C D (by grind only) (by grind only) (by grind only),row_ne C E (by grind only) (by grind only) (by grind only),
      row_ne C F (by grind only) (by grind only) (by grind only)⟩⟩


def label (w i : ℕ) : Label := ⟨((w >>> (5*i))%32)%20, Nat.mod_lt _ (by decide)⟩

def witness (t w : ℕ) := ptest t (label w 0) (label w 1) (label w 2)
  (label w 3) (label w 4) (label w 5) (label w 6) (label w 7) (label w 8)

def adj (m : ℕ) (i : Label) := (m >>> (20*i.val)) % 1048576

def Unpaired (m : ℕ) : Prop :=
  ∃ (P : Finset Point) (f : Label → Point), Function.Injective f ∧
    (∀ p, p ∈ P ↔ ∃ i, f i = p) ∧ (∀ l ∈ spanned P, (onLine P l).card ≤ 3) ∧
    (∀ i j, i ≠ j → ((adj m i).testBit j.val ↔ joinPair (f i,f j) ∈ rich P 2)) ∧
    cleanEdges P = ∅

def otest (m : ℕ) (i j : Label) : Bool :=
  decide (i ≠ j) && (adj m i == 2^j.val) && (adj m j == 2^i.val)

theorem otest_sound {m : ℕ} {i j : Label} (h : otest m i j) : ¬ Unpaired m := by
  rintro ⟨P,f,hi,he,hu,hadj,none⟩
  simp only [otest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨n,ha⟩,hb⟩ := h
  let l := joinPair (f i,f j)
  have hl : l ∈ rich P 2 := (hadj i j n).mp (by rw [ha,Nat.testBit_two_pow]; simp)
  have fi (k : Label) : f k ∈ P := (he _).mpr ⟨k,rfl⟩
  have hli : f i ∈ l := left_mem_affineSpan_pair _ _ _
  have hlj : f j ∈ l := right_mem_affineSpan_pair _ _ _
  have aux (a b : Label) (e : adj m a = 2^b.val) (hal : f a ∈ l) (hbl : f b ∈ l) :
      onlyTripleOff P l (f a) := by
    intro k hk hak ne
    have ht := Sweep.size hk
    have ht' := hu k hk
    by_contra no
    obtain ⟨q,hq,hne⟩ := exists_mem_ne (show 1 < (onLine P k).card from ht) (f a)
    obtain ⟨hm,hq⟩ := mem_onLine.mp hq
    obtain ⟨z,rfl⟩ := (he q).mp hm
    have hn : a ≠ z := fun eq => hne (congrArg f eq.symm)
    have heq := join_eq hk hak hq hne.symm
    have hd := (hadj a z hn).mpr (heq.symm ▸ (mem_rich.mpr ⟨hk,by omega⟩))
    rw [e,Nat.testBit_two_pow,decide_eq_true_eq] at hd
    have := Fin.ext hd
    subst z
    exact ne (heq.symm.trans (join_eq (mem_rich.mp hl).1 hal hbl hne.symm))
  have hs : onLine P l = {f i, f j} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_onLine.mpr ⟨fi _,hli⟩)
        (singleton_subset_iff.mpr (mem_onLine.mpr ⟨fi _,hlj⟩))
    rw [(mem_rich.mp hl).2,card_pair (hi.ne n)]
  have h' : l ∈ cleanEdges P := by
    refine mem_filter.mpr ⟨hl,?_⟩
    intro p hp
    rw [hs,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact aux i j ha hli hlj
    exact aux j i hb hlj hli
  rw [none] at h'
  exact notMem_empty _ h'

/-- A table of type 0 carries all triple incidences. Type 1 records
the ordinary graph for the branch without a clean edge. Type 2 carries
the ranked chart and its triple incidences. -/
def possible (v : ℕ) : Prop :=
  let u := v >>> 2
  if v%4 = 0 then Triangles (u >>> 45)
  else if v%4 = 1 then Unpaired (u >>> 10)
  else ∃ x y, Increasing x ∧ Increasing y ∧ Grid (u%2^1140) ((u >>> 1140)%2^72) x y

def accept (v : ℕ) : Bool :=
  let u := v >>> 2
  if v%4 = 0 then witness (u >>> 45) u
  else if v%4 = 1 then otest (u >>> 10) (label u 0) (label u 1)
  else
    let n := (u >>> 1212)%512
    let lenR := (u >>> 1221)%512
    check (u%2^1140) ((u >>> 1140)%2^72) n (u >>> 1230) lenR (u >>> (1230+32*n))

theorem sound {v : ℕ} (h : accept v) : ¬ possible v := by
  unfold accept at h
  unfold possible
  dsimp only at h ⊢
  split_ifs at h ⊢
  · exact ptest_sound h
  · exact otest_sound h
  rintro ⟨x,y,hx,hy,hg⟩
  exact check_sound h hx hy hg

theorem all_sound {data : List ℕ} (h : data.all accept) : ∀ v ∈ data, ¬ possible v :=
  fun _ hv => sound (List.all_eq_true.mp h _ hv)

end Orchard.Gaps.Cert
