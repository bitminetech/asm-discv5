import EthLib.Networking.Enr.Record
import Reference.Discv5ResultRecord

namespace Discv5.LocalRecord

open EthLib.Networking.Enr
open Discv5.Reference.ResultRecord (localLengthOffset localRecordOffset)

def headerSize : Nat := 24
def recordCapacity : Nat := MAX_RECORD_SIZE

def copyRecord (capacity : Nat) (stored : List (BitVec 8)) : Option (List (BitVec 8)) :=
  if headerSize + stored.length ≤ capacity then some stored else none

/-- The state caches the encoded ENR. The copy preserves that exact encoding
when the caller provides space for the buffer header and complete record. -/
def ethlibRecord (capacity : Nat) (record : Enr) : Option (List (BitVec 8)) :=
  match record.encode with
  | .ok bytes => copyRecord capacity (bytes.data.toList.map UInt8.toBitVec)
  | .error _ => none

theorem copy_eq_ethlib (capacity : Nat) (record : Enr) (bytes : ByteArray)
    (encoded : record.encode = .ok bytes) :
    copyRecord capacity (bytes.data.toList.map UInt8.toBitVec) = ethlibRecord capacity record := by
  unfold ethlibRecord
  rw [encoded]

end Discv5.LocalRecord
