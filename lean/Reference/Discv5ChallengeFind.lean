import Reference.Discv5ByteEqual

namespace Discv5.ChallengeFind

def slotCount : Nat := 32
def slotSize : Nat := 136
def challengesOffset : Nat := 0x37db0
def sentOffset : Nat := 64
def endpointOffset : Nat := 32
def timeout : BitVec 64 := 1000

structure Slot where
  sent : BitVec 64
  identifier : Nat → BitVec 8
  endpoint : Nat → BitVec 8

/-- Sent words encode the caller's clock plus one, with zero reserved for a free slot.
The comparison follows the core's unsigned 64-bit clock arithmetic. -/
def expired (now : BitVec 64) (slot : Slot) : Bool :=
  slot.sent != 0 && !(now + 1 < slot.sent + timeout)

def matchesID (identifier : Nat → BitVec 8) (slot : Slot) : Bool :=
  Discv5.Reference.byteEqual slot.identifier identifier 32 == 1#64

def matchesEndpoint (endpoint : Nat → BitVec 8) (slot : Slot) : Bool :=
  Discv5.Reference.byteEqual slot.endpoint endpoint 32 == 1#64

structure Result where
  selected : Option Nat
  cleared : List Nat
  deriving DecidableEq, Repr

/-- Select the first free candidate, or the oldest valid candidate with ties
resolved by the earlier slot. The ranking timestamp is zero for a free or
expired candidate. -/
def remember (spare : Option (Nat × BitVec 64)) (index : Nat) (sent : BitVec 64) :
    Option (Nat × BitVec 64) :=
  match spare with
  | none => some (index, sent)
  | some (_, earlier) => if sent < earlier then some (index, sent) else spare

/-- Scan until the first valid match. The cleared list contains the sent
words invalidated while visiting the prefix, in table order. The caller's
fallback flag is interpreted as a 64-bit value, with zero disabling fallback. -/
def search (slots : Nat → Slot) (identifier endpoint : Nat → BitVec 8)
    (now any : BitVec 64) : Nat → Nat → Option (Nat × BitVec 64) → Result
  | 0, _, spare => ⟨if any = 0 then none else spare.map Prod.fst, []⟩
  | remaining + 1, index, spare =>
    let current := slots index
    if expired now current then
      let rest := search slots identifier endpoint now any remaining (index + 1) (remember spare index 0)
      ⟨rest.selected, index :: rest.cleared⟩
    else if current.sent != 0 && matchesID identifier current && matchesEndpoint endpoint current then
      ⟨some index, []⟩
    else
      search slots identifier endpoint now any remaining (index + 1) (remember spare index current.sent)

def reference (slots : Nat → Slot) (identifier endpoint : Nat → BitVec 8) (now any : BitVec 64) : Result :=
  search slots identifier endpoint now any slotCount 0 none

end Discv5.ChallengeFind
