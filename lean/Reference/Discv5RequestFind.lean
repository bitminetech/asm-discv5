import Reference.Discv5ByteEqual

namespace Discv5.RequestFind

def slotCount : Nat := 32
def slotSize : Nat := 152
def requestsOffset : Nat := 0x38eb0
def nonceOffset : Nat := 112
def stateOffset : Nat := 124
def nonceSize : Nat := 12

structure Slot where
  marker : BitVec 8
  nonce : Nat → BitVec 8

/-- The native table regards every nonzero request marker as occupied.
Scanning in table order gives the earliest match if a nonce is repeated. -/
def qualifies (needle : Nat → BitVec 8) (slot : Slot) : Bool :=
  (slot.marker != 0) && (Discv5.Reference.byteEqual slot.nonce needle nonceSize == 1#64)

def search (slots : Nat → Slot) (needle : Nat → BitVec 8) (start : Nat) : Nat → Option Nat
  | 0 => none
  | remaining + 1 =>
    if qualifies needle (slots start) then some start else search slots needle (start + 1) remaining

def reference (slots : Nat → Slot) (needle : Nat → BitVec 8) : Option Nat :=
  search slots needle 0 slotCount

end Discv5.RequestFind
