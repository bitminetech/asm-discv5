import Models.Discv5NodeAddRISCV64Platform
import Models.Discv5ENREndpointRISCV64Flow

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Access Placement view)

def decisionPointer (p : Placement) (s : Machine) : Decision → Address
  | .omit => 0
  | .retain i | .refresh i _ | .install i _ _ _ => slotAddress (tableView p s) i

def slotByte (p : Placement) (s : Machine) (slot : Address) (i : Nat) : UInt8 :=
  UInt8.ofBitVec ((view p s).byteAt (slot + BitVec.ofNat 64 i))

def SlotOwns (p : Placement) (initial : Machine) (index : Nat) (physical : Address) : Prop :=
  ∃ address, (⟨slotAddress (tableView p initial) index,448⟩ : Region).Contains address ∧ p.physical address = physical

def RegionOwns (p : Placement) (region : Region) (physical : Address) : Prop :=
  ∃ address, region.Contains address ∧ p.physical address = physical

structure PublicSlotEq (left right : Slot) : Prop where
  marker : left.marker = right.marker
  bucket : left.bucket = right.bucket
  sequence : left.sequence = right.sequence
  added : left.added = right.added
  endpoint : left.endpoint = right.endpoint
  identifier : left.marker ≠ 0#8 → left.id = right.id

def endpointFields (p : Placement) (s : Machine) : Discv5.ENREndpoint.RecordFields :=
  Discv5.ENREndpoint.RISCV64.fields (view p s) (enrBase s)

/-- The routing fields and addresses that determine the observations of an invocation.
The compressed key, serialized record bytes, and identifiers in vacant slots are private. -/
structure PublicEq (p q : Placement) (a b : Machine) (left right : EthLib.Networking.Enr.Enr) : Prop where
  sp : stackPointer a = stackPointer b
  continuation : continuation a = continuation b
  scratch : scratchBase a = scratchBase b
  enrAddress : enrBase a = enrBase b
  recordAddress : recordBase a = recordBase b
  payloadAddress : payloadBase p a = payloadBase q b
  payloadLength : recordLength p a = recordLength q b
  stateAddress : stateBase p a = stateBase q b
  tableAddress : tableBase p a = tableBase q b
  localId : (tableView p a).localId = (tableView q b).localId
  nodeId : (decodedRecord p a left).id = (decodedRecord q b right).id
  sequence : left.seq = right.seq
  endpointProjection : udpProjection left = udpProjection right
  layout4 : Discv5.ENREndpoint.RISCV64.route4 (endpointFields p a) =
    Discv5.ENREndpoint.RISCV64.route4 (endpointFields q b)
  layout6 : Discv5.ENREndpoint.RISCV64.route6 (endpointFields p a) =
    Discv5.ENREndpoint.RISCV64.route6 (endpointFields q b)
  specific6 : (endpointFields p a).presence.getLsbD 3 = (endpointFields q b).presence.getLsbD 3
  inherit4 : (endpointFields p a).presence.getLsbD 1 = (endpointFields q b).presence.getLsbD 1
  nonzero4 : (endpointFields p a).port4 = 0#64 ↔ (endpointFields q b).port4 = 0#64
  nonzero6 : (endpointFields p a).port6 = 0#64 ↔ (endpointFields q b).port6 = 0#64
  policy : (tableView p a).policy = (tableView q b).policy
  now : now p a = now q b
  refresh : nextRefresh p a = nextRefresh q b
  slots : ∀ i < Discv5.Reference.NodeCount.slots,
    PublicSlotEq ((tableView p a).slots i) ((tableView q b).slots i)

def EventGranted (p : Placement) (initial : Machine) (base : Address) (e : Access) : Prop :=
  (∀ a w, (a,w) ∈ e.granules → ∀ i < w, Text base (a + BitVec.ofNat 64 i) ∧
    p.executable (a + BitVec.ofNat 64 i)) ∧
  (∀ a w, e.read = some (a,w) → ∀ i < w, Readable p initial (a + BitVec.ofNat 64 i) ∧
    p.readable (a + BitVec.ofNat 64 i)) ∧
  (∀ a w, e.write = some (a,w) → ∀ i < w, Writable p initial (a + BitVec.ofNat 64 i) ∧
    p.writable (a + BitVec.ofNat 64 i))

/-- Peers can patch an ordinary physical byte disjoint from the invocation's
code and data mappings. -/
def PeerOutside (p : Placement) (s : Machine) (base : Address) (physical : Address) : Prop :=
  p.ordinary physical ∧
    ∀ address, Text base address ∨ Readable p s address ∨ Writable p s address →
      p.physical address ≠ physical

def patch (s : Machine) (physical : Address) (byte : BitVec 8) : Machine :=
  {s with mem := s.mem.insert physical.toNat byte}

def stackSafe (s t : Machine) : Prop :=
  ∃ sp : Address, t.regs.get? .x2 = some sp ∧
    (stack s).base.toNat ≤ sp.toNat ∧ sp.toNat ≤ (stackPointer s).toNat

def time (charge : Access → Nat) (trace : List Access) : Nat := (trace.map charge).sum

end Discv5.NodeAdd.RISCV64
