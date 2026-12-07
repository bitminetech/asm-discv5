import Reference.Discv5RequestFind

namespace Discv5.RequestMatch

def slotCount : Nat := 32
def slotSize : Nat := 152
def requestsOffset : Nat := 0x38eb0

def comparedSize : Nat := 32

structure Slot where
  marker : BitVec 8
  kind : BitVec 8
  requestId : BitVec 64
  nodeId : Nat → BitVec 8
  endpoint : Nat → BitVec 8

structure Query where
  kind : BitVec 64
  requestId : BitVec 64
  nodeId : Nat → BitVec 8
  endpoint : Nat → BitVec 8

def idMatch (query : Query) (slot : Slot) : Bool :=
  Discv5.Reference.byteEqual slot.nodeId query.nodeId comparedSize == 1#64

def endpointMatch (query : Query) (slot : Slot) : Bool :=
  Discv5.Reference.byteEqual slot.endpoint query.endpoint comparedSize == 1#64

def qualifies (query : Query) (slot : Slot) : Bool :=
  (slot.marker != 0#8) && (slot.kind.zeroExtend 64 == query.kind) &&
    (slot.requestId == query.requestId) && idMatch query slot && endpointMatch query slot

/-- Return the earliest occupied slot matching the full request ID, type,
node ID and endpoint. The simultaneous presence of multiple matches is allowed. -/
def search (slots : Nat → Slot) (query : Query) (start : Nat) : Nat → Option Nat
  | 0 => none
  | remaining + 1 =>
    if qualifies query (slots start) then some start else search slots query (start + 1) remaining

def reference (slots : Nat → Slot) (query : Query) : Option Nat :=
  search slots query 0 slotCount

end Discv5.RequestMatch
