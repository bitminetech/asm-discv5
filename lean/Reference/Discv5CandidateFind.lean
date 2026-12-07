import Reference.Discv5ByteEqual

namespace Discv5.Reference.CandidateFind

def capacity : Nat := 16
def countOffset : Nat := 48
def arrayOffset : Nat := 56
def slotSize : Nat := 112
def lookupSize : Nat := arrayOffset + capacity * slotSize
def identifierSize : Nat := 32

def slotAddress (lookup : BitVec 64) (index : Nat) : BitVec 64 :=
  lookup + BitVec.ofNat 64 (arrayOffset + index * slotSize)

def idMatches (query : Nat → BitVec 8) (ids : Nat → Nat → BitVec 8) (index : Nat) : Bool :=
  Discv5.Reference.byteEqual (ids index) query identifierSize == 1#64

def find (query : Nat → BitVec 8) (ids : Nat → Nat → BitVec 8) (count : Nat) : Option Nat :=
  (List.range count).find? (idMatches query ids)

def result (lookup : BitVec 64) (query : Nat → BitVec 8) (ids : Nat → Nat → BitVec 8)
    (count : Nat) : BitVec 64 :=
  ((find query ids count).map (slotAddress lookup)).getD 0

end Discv5.Reference.CandidateFind
