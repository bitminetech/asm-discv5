import Reference.Discv5Action

namespace Discv5.EmitDone

def length : Nat := 56
def kind : BitVec 64 := 3
def targetOffset : Nat := 16
def foundOffset : Nat := 48

structure Record where
  reservation : Action.Reservation
  target : Nat → BitVec 8
  found : BitVec 64

def reference (capacity used : Nat) (target : Nat → BitVec 8) (found : BitVec 64) : Option Record :=
  (Action.reference capacity used length kind).map fun reservation => ⟨reservation, target, found⟩

/-- The common action header is followed by the 32-byte lookup target and
the little-endian number of records found. -/
def Record.byte (record : Record) (index : Nat) : BitVec 8 :=
  if index < targetOffset then record.reservation.byte index
  else if index < foundOffset then record.target (index - targetOffset)
  else Action.littleByte record.found (index - foundOffset)

end Discv5.EmitDone
