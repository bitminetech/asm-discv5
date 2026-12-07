import Reference.Discv5NodeCount

namespace Discv5.Reference.NodeRemove

open NodeCount (Slot)

abbrev slots := NodeCount.slots
abbrev slotSize := NodeCount.slotSize
abbrev slotAddress := NodeCount.slotAddress
abbrev resultAddress := NodeCount.resultAddress

def qualifies (bucket : BitVec 8) (slot : Slot) : Bool :=
  slot.marker == 2#8 && slot.bucket == bucket

/-- An equal timestamp replaces the incumbent because the scan visits slot
indices in increasing order. -/
def update (data : Nat → Slot) (bucket : BitVec 8) (current : Option Nat) (i : Nat) : Option Nat :=
  if qualifies bucket (data i) then
    match current with
    | none => some i
    | some old => if (data i).added.ult (data old).added then some old else some i
  else current

def scan (data : Nat → Slot) (bucket : BitVec 8) (n : Nat) : Option Nat :=
  (List.range n).foldl (update data bucket) none

def promoted (data : Nat → Slot) (removed : Nat) : Option Nat :=
  let node := data removed
  if node.marker = 1#8 then scan data node.bucket slots else none

inductive Store where
  | byte (address : BitVec 64) (value : BitVec 8)
  | word (address : BitVec 64) (value : BitVec 64)
  deriving DecidableEq

def promoteStores (address now : BitVec 64) : List Store :=
  [.byte (address + 104#64) 1, .byte (address + 106#64) 0, .byte (address + 107#64) 0,
   .word (address + 128#64) now]

def stores (data : Nat → Slot) (table : BitVec 64) (removed : Nat) (now : BitVec 64) : List Store :=
  .byte (slotAddress table removed + 104#64) 0 ::
    ((promoted data removed).map (fun i => promoteStores (slotAddress table i) now)).getD []

end Discv5.Reference.NodeRemove
