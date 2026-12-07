import Reference.Discv5LoadBE

namespace Discv5.LoadBE

/-- The common data operation in the three assembly loops, after the byte load.
This abstraction does not interpret the machine instructions or address space. -/
def appendByte (value : BitVec 64) (byte : UInt8) : BitVec 64 :=
  (value <<< 8) ||| byte.toBitVec.zeroExtend 64

def accumulate : BitVec 64 → List UInt8 → BitVec 64
  | value, [] => value
  | value, head :: tail => accumulate (appendByte value head) tail

end Discv5.LoadBE
