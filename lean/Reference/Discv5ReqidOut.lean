import Reference.Discv5RLPBytes

namespace Discv5.ReqidOut

def sourceOffset : Nat := 0x40
def lengthOffset : Nat := 0x48
def destinationOffset : Nat := 0x2b08
def requestIdCapacity : Nat := 8

def reference (identifier : List (BitVec 8)) : List (BitVec 8) :=
  Discv5.RLPBytes.reference identifier

def endPointer (destination : BitVec 64) (identifier : List (BitVec 8)) : BitVec 64 :=
  destination + BitVec.ofNat 64 (reference identifier).length

end Discv5.ReqidOut
