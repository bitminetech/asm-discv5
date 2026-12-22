import Models.Discv5OnDatagramImage
import Reference.Discv5OnDatagram

namespace Discv5.OnDatagram

inductive Block where
  | entry | family | clear | packet | decode | status | message | challenge
  | afterMessage | afterChallenge | exit
  | call (callee : Edge)
  deriving DecidableEq, Repr

def order : List Block :=
  [.entry,.call .copyEndpoint,.family,.clear,.packet,.call .copyPacket,
   .decode,.call .packetDecode,.status,.message,.call .messagePacket,.afterMessage,
   .challenge,.call .whoareyou,.afterChallenge,.call .handshake,.exit]

theorem all_blocks (b : Block) : b ∈ order := by
  cases b with
  | call e => cases e <;> decide +kernel
  | _ => decide +kernel

structure Route where
  ipv4 : Bool
  destination : Option Handler
  deriving DecidableEq, Repr

def route (i : Input) : Route :=
  ⟨decide (i.sender.family = 4),(reference i).map Delivery.destination⟩

def select : Option Handler → List Block
  | none => []
  | some .message => [.message,.call .messagePacket,.afterMessage]
  | some .whoareyou => [.message,.challenge,.call .whoareyou,.afterChallenge]
  | some .handshake => [.message,.challenge,.call .handshake]

def path (r : Route) : List Block :=
  [.entry,.call .copyEndpoint,.family] ++ (if r.ipv4 then [.clear] else []) ++
    [.packet,.call .copyPacket,.decode,.call .packetDecode,.status] ++ select r.destination ++ [.exit]

def Block.edge : Block → Option Edge
  | .call e => some e
  | _ => none

def Handler.edge : Handler → Edge
  | .message => .messagePacket
  | .whoareyou => .whoareyou
  | .handshake => .handshake

theorem calls (r : Route) :
    (path r).filterMap Block.edge = [.copyEndpoint,.copyPacket,.packetDecode] ++
      (r.destination.map Handler.edge).toList := by
  rcases r with ⟨v, _ | h⟩
  · cases v <;> rfl
  · cases v <;> cases h <;> rfl

/-- The fields needed to select the wrapper instructions and copy lengths.
    The child policies additionally govern accesses inside each callee. -/
structure Public (i j : Input) : Prop where
  family : (i.sender.family = 4) ↔ (j.sender.family = 4)
  size : i.packet.size = j.packet.size
  flag : (reference i).map Delivery.destination = (reference j).map Delivery.destination

theorem Public.route_eq {i j : Input} (h : Public i j) : route i = route j := by
  simp only [route,h.flag,h.family]

end Discv5.OnDatagram
