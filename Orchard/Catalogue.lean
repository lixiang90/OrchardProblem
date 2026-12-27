module

public import Orchard.Tables00
public import Orchard.Tables01
public import Orchard.Tables02
public import Orchard.Tables03
public import Orchard.Tables04
public import Orchard.Tables05
public import Orchard.Tables06
public import Orchard.Tables07
public import Orchard.Tables08
public import Orchard.Tables09
public import Orchard.Tables10
public import Orchard.Tables11
public import Orchard.Tables12
public import Orchard.Tables13
public import Orchard.Tables14
public import Orchard.Tables15

/-! The labelled tables exported from the 20-point search. Their exclusion
does not by itself establish completeness of the underlying search. -/
@[expose] public section
noncomputable section
namespace Orchard.Gaps.Cert

def catalogue : Packet 76688 :=
  (Packet.join (Packet.join (Packet.join (Packet.join batch00 batch01) (Packet.join batch02 batch03)) (Packet.join (Packet.join batch04 batch05) (Packet.join batch06 batch07))) (Packet.join (Packet.join (Packet.join batch08 batch09) (Packet.join batch10 batch11)) (Packet.join (Packet.join batch12 batch13) (Packet.join batch14 batch15))))

theorem catalogue_excluded :
    catalogue.data.length = 76688 ∧ ∀ v ∈ catalogue.data, ¬ possible v :=
  ⟨catalogue.verified.1,catalogue.exclude⟩

end Orchard.Gaps.Cert
