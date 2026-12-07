import Reference.Discv5ByteEqual

namespace Discv5.SessionFind

def slotCount : Nat := 256
def slotSize : Nat := 112
def sessionsOffset : Nat := 0x30db0
def identifierOffset : Nat := 0
def endpointOffset : Nat := 32
def stateOffset : Nat := 64
def identifierSize : Nat := 32
def endpointSize : Nat := 32

structure Slot where
  marker : BitVec 64
  identifier : Nat → BitVec 8
  endpoint : Nat → BitVec 8

/-- The native table regards every nonzero used word as occupied. The first
slot with a matching node ID and endpoint is returned. -/
def qualifies (needle endpoint : Nat → BitVec 8) (slot : Slot) : Bool :=
  (slot.marker != 0) && (Discv5.Reference.byteEqual slot.identifier needle identifierSize == 1#64) &&
    (Discv5.Reference.byteEqual slot.endpoint endpoint endpointSize == 1#64)

def search (slots : Nat → Slot) (needle endpoint : Nat → BitVec 8) (start : Nat) : Nat → Option Nat
  | 0 => none
  | remaining + 1 =>
    if qualifies needle endpoint (slots start) then some start else search slots needle endpoint (start + 1) remaining

def reference (slots : Nat → Slot) (needle endpoint : Nat → BitVec 8) : Option Nat :=
  search slots needle endpoint 0 slotCount

end Discv5.SessionFind
