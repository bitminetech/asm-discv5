import ImportedProofs.Discv5SendMessage.Encode
import ImportedProofs.Discv5PacketEncode.Workspace

namespace Discv5.SendMessage

open Crypto.Baseline (Region Address)
open PacketEncode.Layout (WellLocated)

/-- Replies borrow the sender fields from the received packet. Outgoing
    requests and resends borrow the corresponding live request slot. -/
inductive Source where
  | reply
  | request (index : Fin 32)

structure Layout where
  state : Address
  scratch : Region
  actions : Region
  origin : Source
  messageOffset : Nat
  isa : PacketEncode.Architecture
  sp : Address

namespace Layout

def stateArea (l : Layout) : Region := ⟨l.state,245392⟩

def atOffset (r : Region) (off n : Nat) : Region := ⟨r.base + BitVec.ofNat 64 off,n⟩
def target (l : Layout) : Region :=
  match l.origin with
  | .reply => atOffset l.scratch 176 32
  | .request j => atOffset l.stateArea (233136 + 152*j.val) 32

def endpoint (l : Layout) : Region :=
  match l.origin with
  | .reply => atOffset l.scratch 32 32
  | .request j => atOffset l.stateArea (233136 + 152*j.val + 72) 32

def sourceId (l : Layout) := atOffset l.stateArea 72 32
def seed (l : Layout) := atOffset l.stateArea 112 32
def cursor (l : Layout) := atOffset l.stateArea 144 8
def slot (l : Layout) (j : Nat) := atOffset l.stateArea (200112 + 112*j) 112
def writeKey (l : Layout) (j : Nat) := atOffset l.stateArea (200112 + 112*j + 72) 16
def header (l : Layout) := atOffset l.scratch 1200 1064
def iv (l : Layout) := atOffset l.scratch 1200 16
def nonce (l : Layout) := atOffset l.scratch 1216 12
def outgoingId (l : Layout) := atOffset l.scratch 1240 32
def plaintext (l : Layout) := atOffset l.scratch 5472 1304
def output (l : Layout) := atOffset l.scratch 6776 1304
def probeKey (l : Layout) := atOffset l.scratch 13064 16
def probeData (l : Layout) := atOffset l.scratch 13096 48

def own (l : Layout) : Nat :=
  match l.isa with | .arm64 => 96 | .x86_64 => 72 | .riscv64 => 112

def linkBytes (l : Layout) := (PacketEncode.Frame.mk l.isa l.sp).linkSize
def childSP (l : Layout) := l.sp - BitVec.ofNat 64 (l.own + l.linkBytes)
def frame (l : Layout) : PacketEncode.Frame := ⟨l.isa,l.childSP⟩
def depth (l : Layout) := l.own + l.linkBytes + l.frame.depth
def stack (l : Layout) : Region := ⟨l.sp - BitVec.ofNat 64 l.depth,l.depth + l.linkBytes⟩

def encoder (l : Layout) (hit : Option Nat) (count : Word) : PacketEncode.Layout where
  head := l.header.base
  dest := l.target.base
  key := match hit with | none => l.probeKey.base | some j => (l.writeKey j).base
  message := if hit.isSome then l.plaintext else l.probeData
  packet := l.output
  messageOffset := if hit.isSome then l.messageOffset else 24
  recordOffset := 24
  recordCount := count

/-- The state, scratch, queue and stack extents are caller grants. No
    received length or packet field supplies an allocation bound. -/
structure Valid (l : Layout) (i : Input) : Prop where
  state : WellLocated l.stateArea
  scratch : WellLocated l.scratch
  actions : WellLocated l.actions
  room : 65536 ≤ l.scratch.bytes
  scratchFits : l.scratch.bytes < 2^64
  queue : l.actions.bytes = i.capacity
  aligned : i.capacity % 8 = 0 ∧ i.used % 8 = 0
  capacity : 24 + i.used ≤ i.capacity
  capacityFits : i.capacity < 2^64
  stateScratch : l.stateArea.Disjoint l.scratch
  stateActions : l.stateArea.Disjoint l.actions
  scratchActions : l.scratch.Disjoint l.actions
  stackState : l.stack.Disjoint l.stateArea
  stackScratch : l.stack.Disjoint l.scratch
  stackActions : l.stack.Disjoint l.actions
  stackRoom : l.depth ≤ l.sp.toNat
  stackTop : l.sp.toNat + l.linkBytes ≤ 2^64
  stackAlign : l.sp.toNat % 16 = l.linkBytes
  message : (Crypto.Reference.ByteList.mk 1304 l.messageOffset i.plaintext).WellFormed

end Layout
end Discv5.SendMessage
