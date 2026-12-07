import Init

namespace Discv5.Reference.NodeCount

def slots : Nat := 442
def statePointerOffset : Nat := 8
def tableOffset : Nat := 2096
def slotSize : Nat := 448
def stateOffset : Nat := 104
def bucketOffset : Nat := 105
def addedOffset : Nat := 120

structure Slot where
  marker : BitVec 8
  bucket : BitVec 8
  added : BitVec 64

def qualifies (bucket kind : BitVec 64) (slot : Slot) : Bool :=
  slot.marker != 0 && slot.marker.zeroExtend 64 == kind && slot.bucket.zeroExtend 64 == bucket

structure Result where
  count : Nat := 0
  free : Option Nat := none
  oldest : Option Nat := none

/-- A free marker takes precedence over filters. For a minimum timestamp tie
the earlier table slot wins. The scan uses the full register-sized filters. -/
def update (table : Nat → Slot) (bucket kind : BitVec 64) (acc : Result) (index : Nat) :
    Result :=
  let slot := table index
  if slot.marker = 0#8 then
    { acc with free := acc.free.orElse (fun () => some index) }
  else if qualifies bucket kind slot then
    { acc with
      count := acc.count + 1
      oldest := match acc.oldest with
        | none => some index
        | some old => if slot.added.ult (table old).added then some index else some old }
  else acc

def count (table : Nat → Slot) (bucket kind : BitVec 64) : Result :=
  (List.range slots).foldl (update table bucket kind) {}

def slotAddress (table : BitVec 64) (index : Nat) : BitVec 64 :=
  table + BitVec.ofNat 64 (slotSize * index)

def resultAddress (table : BitVec 64) : Option Nat → BitVec 64
  | none => 0
  | some index => slotAddress table index

end Discv5.Reference.NodeCount
