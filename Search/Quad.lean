import Search.Words

/-! Check a merged list of the endpoint keys for the four-point-line
branch. Store twice the key on the first side, twice the key plus one
on the second side. Equal keys across sides would violate strict order. -/
namespace Orchard.Gaps.Words.Quad

def swapPairs : List ℕ → List ℕ
  | a::b::t => b::a::swapPairs t
  | t => t

def key (r : List ℕ) : ℕ := r.foldl (fun n i => 9*n+i) 0

def left (r : List ℕ) := 2*key r
def right (r : List ℕ) := 2*key (swapPairs r.reverse)+1

theorem recover {l r : List ℕ} (h : aligns 0 l r) : l = swapPairs r := by
  induction l using List.twoStepInduction generalizing r with
  | nil => cases r <;> simp [aligns,swapPairs] at *
  | singleton a =>
    cases r with
    | nil => simp [aligns] at h
    | cons b t => cases t <;> simp [aligns] at h
  | cons_cons a b l ih =>
    cases r with
    | nil => simp [aligns] at h
    | cons z t =>
      cases t with
      | nil => simp [aligns] at h
      | cons y v =>
        simp [aligns] at h
        obtain ⟨⟨⟨_,rfl⟩,rfl⟩,e⟩ := h
        rw [swapPairs,ih e]

def first (n : ℕ) := n%2 == 0

def sorted (hi : ℕ) : ℕ → List ℕ → Bool
  | lo, [] => decide (lo ≤ hi)
  | lo, n::ns => decide (lo ≤ n/2) && sorted hi (n/2+1) ns

structure RangeOK (lo hi : ℕ) (ns : List ℕ) : Prop where
  bounds : ∀ n ∈ ns, lo ≤ n/2 ∧ n/2 < hi
  chain : ns.Pairwise fun a b => a/2 < b/2

theorem sorted_sound {hi lo : ℕ} {ns : List ℕ} (h : sorted hi lo ns) :
    lo ≤ hi ∧ RangeOK lo hi ns := by
  induction ns generalizing lo with
  | nil => exact ⟨of_decide_eq_true h,by constructor <;> simp⟩
  | cons n ns ih =>
    simp only [sorted,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨le,bd,pw⟩ := ih h.2
    refine ⟨by omega,?_,List.pairwise_cons.mpr ⟨fun a ha => (bd a ha).1,pw⟩⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · omega
    have := bd a ha
    omega

structure Block (lo hi s t : ℕ) where
  data : List ℕ
  valid : RangeOK lo hi data
  size : data.length = s+t
  count : data.countP first = s

def checked (lo hi s t : ℕ) (ns : List ℕ)
    (h : sorted hi lo ns ∧ ns.length = s+t ∧ ns.countP first = s) : Block lo hi s t :=
  ⟨ns,(sorted_sound h.1).2,h.2.1,h.2.2⟩

def join {lo m hi s t u v : ℕ} (a : Block lo m s t) (b : Block m hi u v)
    (hl : lo ≤ m) (hr : m ≤ hi) : Block lo hi (s+u) (t+v) where
  data := a.data ++ b.data
  valid := by
    refine ⟨?_,List.pairwise_append.mpr ⟨a.valid.chain,b.valid.chain,?_⟩⟩
    · intro n hn
      rcases List.mem_append.mp hn with h|h
      · have := a.valid.bounds n h
        omega
      have := b.valid.bounds n h
      omega
    exact fun x hx y hy => ((a.valid.bounds x hx).2).trans_le (b.valid.bounds y hy).1
  size := by rw [List.length_append,a.size,b.size]; omega
  count := by rw [List.countP_append,a.count,b.count]

lemma exclusive {lo hi : ℕ} {ns : List ℕ} (h : RangeOK lo hi ns)
    {i j : ℕ} (hi' : i ∈ ns) (hj' : j ∈ ns) (he : i/2 = j/2) : i = j := by
  have pw := h.chain
  clear h
  induction ns with
  | nil => simp at hi'
  | cons n ns ih =>
    obtain ⟨bd,pw⟩ := List.pairwise_cons.mp pw
    rcases List.mem_cons.mp hi' with h|h <;> rcases List.mem_cons.mp hj' with g|g
    · exact h.trans g.symm
    · have := bd j g; omega
    · have := bd i h; omega
    exact ih h g pw

theorem no_match {lo hi s t : ℕ} (b : Block lo hi s t)
    (L R : List ℕ) (hl : left L ∈ b.data) (hr : right R ∈ b.data) :
    ¬ aligns 0 L R.reverse := by
  intro h
  have e := recover h
  have := exclusive b.valid hl hr (by simp only [left,right,e]; omega)
  unfold left right at this
  omega

end Orchard.Gaps.Words.Quad
