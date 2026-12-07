import Init

namespace Discv5.Reference.ResultRecord


def capacity : Nat := 300
def statePointerOffset : BitVec 64 := 8
def localLengthOffset : BitVec 64 := 184
def localRecordOffset : BitVec 64 := 192
def slotLengthOffset : BitVec 64 := 136
def slotRecordOffset : BitVec 64 := 144

/-- The local record is embedded in State. A nonzero result is a borrowed
routing-table slot with its own length and record storage. -/
def access (word : BitVec 64 → BitVec 64) (scratch result : BitVec 64) :
    BitVec 64 × BitVec 64 :=
  if result = 0#64 then
    let state := word (scratch + statePointerOffset)
    (state + localRecordOffset, word (state + localLengthOffset))
  else (result + slotRecordOffset, word (result + slotLengthOffset))

end Discv5.Reference.ResultRecord
