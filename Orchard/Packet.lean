module

public import Orchard.TableCheck

/-! Small independent chunks let the kernel check one complete list
at a time. Concatenation combines their proofs without evaluating them again. -/
@[expose] public section
noncomputable section
namespace Orchard.Gaps.Cert

structure Packet (n : ℕ) where
  data : List ℕ
  verified : data.length = n ∧ data.all accept

def Packet.join {n m : ℕ} (a : Packet n) (b : Packet m) : Packet (n+m) where
  data := a.data ++ b.data
  verified := by
    rw [List.length_append,a.verified.1,b.verified.1,List.all_append,a.verified.2,b.verified.2]
    exact ⟨rfl,rfl⟩

theorem Packet.exclude {n : ℕ} (p : Packet n) : ∀ v ∈ p.data, ¬ possible v :=
  all_sound p.verified.2

end Orchard.Gaps.Cert
