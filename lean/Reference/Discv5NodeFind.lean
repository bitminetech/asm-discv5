import Reference.Discv5ByteEqual

namespace Discv5.NodeFind

def slotCount : Nat := 442
def slotSize : Nat := 448
def nodesOffset : Nat := 0x830
def identifierOffset : Nat := 0
def stateOffset : Nat := 104
def identifierSize : Nat := 32

structure Slot where
  marker : BitVec 8
  identifier : Nat → BitVec 8

/-- The native table regards every nonzero node marker as occupied.
Scanning in table order gives the earliest match if a identifier is repeated. -/
def qualifies (needle : Nat → BitVec 8) (slot : Slot) : Bool :=
  (slot.marker != 0) && (Discv5.Reference.byteEqual slot.identifier needle identifierSize == 1#64)

def search (slots : Nat → Slot) (needle : Nat → BitVec 8) (start : Nat) : Nat → Option Nat
  | 0 => none
  | remaining + 1 =>
    if qualifies needle (slots start) then some start else search slots needle (start + 1) remaining

def reference (slots : Nat → Slot) (needle : Nat → BitVec 8) : Option Nat :=
  search slots needle 0 slotCount

end Discv5.NodeFind
