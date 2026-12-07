import EthLib.Networking.Enr.Record

namespace Discv5.EntrySet

open EthLib.Serialization.Rlp (Item)

def capacity : Nat := 16
def keyCapacity : Nat := 16
def valueCapacity : Nat := 64
def countOffset : Nat := 496
def entriesOffset : Nat := 504
def slotSize : Nat := 96
def keyOffset : Nat := 8
def valueOffset : Nat := 24

structure Entry where
  key : List UInt8
  value : List UInt8
  deriving DecidableEq

def Entry.enrPair (entry : Entry) : ByteArray × Item :=
  (⟨entry.key.toArray⟩, .bytes ⟨entry.value.toArray⟩)

def Entry.Valid (entry : Entry) : Prop :=
  0 < entry.key.length ∧ entry.key.length ≤ keyCapacity ∧ entry.value.length ≤ valueCapacity

/-- The insertion boundary is the first key at or above the new key. List
ordering on bytes is the order used by EthLib for ENR keys. -/
def insertionIndex (entries : List Entry) (key : List UInt8) : Nat :=
  (entries.takeWhile fun entry => decide (EthLib.Networking.Enr.keyLt entry.enrPair.1 ⟨key.toArray⟩)).length

inductive Outcome where
  | full
  | replaced (index : Nat)
  | inserted (index : Nat)
  deriving DecidableEq

def decideUpdate (entries : List Entry) (key : List UInt8) : Outcome :=
  let index := insertionIndex entries key
  match entries[index]? with
  | some old =>
    if old.key = key then .replaced index
    else if entries.length < capacity then .inserted index else .full
  | none => if entries.length < capacity then .inserted index else .full

def update (entries : List Entry) (entry : Entry) : Outcome × List Entry :=
  match decideUpdate entries entry.key with
  | .full => (.full, entries)
  | .replaced i => (.replaced i, entries.set i entry)
  | .inserted i => (.inserted i, entries.take i ++ entry :: entries.drop i)

/-- Byte effects of overwriting a slot. This preserves metadata padding and
unused space after each active prefix. -/
def overwriteByte (entry : Entry) (old : Nat → UInt8) (offset : Nat) : UInt8 :=
  if offset = 0 then UInt8.ofNat entry.key.length
  else if offset = 1 then UInt8.ofNat entry.value.length
  else if keyOffset ≤ offset ∧ offset < keyOffset + entry.key.length then
    entry.key[offset - keyOffset]!
  else if valueOffset ≤ offset ∧ offset < valueOffset + entry.value.length then
    entry.value[offset - valueOffset]!
  else old offset

/-- Each shifted record is copied from its entire original slot. The updated
slot retains its previous padding and unused payload bytes. -/
def outputByte (outcome : Outcome) (entry : Entry) (old : Nat → Nat → UInt8)
    (count slot offset : Nat) : UInt8 :=
  match outcome with
  | .full => old slot offset
  | .replaced i => if slot = i then overwriteByte entry (old i) offset else old slot offset
  | .inserted i =>
    if slot = i then overwriteByte entry (old i) offset
    else if i < slot ∧ slot ≤ count then old (slot - 1) offset
    else old slot offset

end Discv5.EntrySet
