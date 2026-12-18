import ImportedProofs.Discv5OnMessagePacket.Ports
import ImportedProofs.Discv5SendMessage.Inputs

namespace Discv5.OnMessagePacket

open SendMessage (Layout SameField SameSlot chosen selected lookup_exact)

variable {i : Input} {l : Layout} {d : SendMessage.Input}

/-- A reply uses the inbound ID and address. The read key is separate from
    the outbound key, nonce and counter in the same physical record. -/
structure PeerTable (i : Input) (d : SendMessage.Input) : Prop where
  id : d.peer = i.sender
  udp : d.destination = i.endpoint
  padding : d.padding = i.padding
  slots : ∀ k < 256, SameSlot (i.sessions k) (d.sessions k).slot

theorem PeerTable.sender (h : PeerTable i d) :
    SameField (extend i.peer) d.idByte := by
  intro k hk
  have fit : k < d.peer.toArray.size := by simpa using hk
  rw [extend,dif_pos hk,SendMessage.Input.idByte,getElem!_pos _ k fit]
  simp only [h.id]
  rfl

theorem PeerTable.address (h : PeerTable i d) :
    SameField (extend i.address) d.endpointByte := by
  intro k hk
  rw [extend,dif_pos hk,SendMessage.Input.endpointByte,dif_pos hk,h.udp,h.padding]
  rfl

theorem PeerTable.found (h : PeerTable i d) : session i = selected d :=
  lookup_exact h.slots h.sender h.address

def located (l : Layout) (i : Input) :=
  ((session i).map fun k => (l.slot k).base).getD 0

theorem PeerTable.located_eq (h : PeerTable i d) (l : Layout) :
    located l i = chosen l d := by
  rw [located,h.found]
  rfl

theorem PeerTable.branch (h : PeerTable i d) (valid : l.Valid d) :
    located l i = 0 ↔ session i = none := by
  rw [h.located_eq,h.found,SendMessage.session_branch valid]

theorem session_slot {k : Nat} (h : session i = some k) (l : Layout) :
    located l i = (l.slot k).base := by rw [located,h]; rfl

theorem session_address {k : Nat} (h : session i = some k) (l : Layout) :
    located l i + 88 = l.state + BitVec.ofNat 64 (200112 + 112*k + 88) ∧
    located l i + 64 = l.state + BitVec.ofNat 64 (200112 + 112*k + 64) := by
  rw [session_slot h]
  simp only [Layout.slot,Layout.atOffset,Layout.stateArea,BitVec.add_assoc,BitVec.ofNat_add]
  exact ⟨rfl,rfl⟩

end Discv5.OnMessagePacket
