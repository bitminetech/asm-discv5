import EthLib.Serialization.Rlp.Item

namespace Discv5.Reference.MsgField

def itemsOffset : Nat := 23776
def headerSize : Nat := 24
def capacity : Nat := 1280
def recordSize : Nat := 32
def arrayOffset : Nat := 8
def subtreeCountOffset : Nat := 24

/-- The immediate child subtrees occupy contiguous spans in the decoder's
preorder output. Their spans count records, including each subtree root. -/
structure Layout where
  childSpans : List Nat

def Layout.records (layout : Layout) : Nat := 1 + layout.childSpans.sum

def Layout.Valid (layout : Layout) : Prop :=
  layout.records ≤ capacity ∧ ∀ n ∈ layout.childSpans, 0 < n

def EncodedTail (records : Nat → BitVec 64) (start : Nat) : List Nat → Prop
  | [] => True
  | width :: rest =>
      records start = BitVec.ofNat 64 width ∧ EncodedTail records (start + width) rest

def subtreeStart (spans : List Nat) (index : Nat) : Nat :=
  1 + (spans.take index).sum

/-- Look up a direct child, skipping the descendants of earlier children. -/
def Layout.field (layout : Layout) (index : Nat) : Option Nat :=
  if index < layout.childSpans.length then some (subtreeStart layout.childSpans index) else none

def recordAddress (base : BitVec 64) (index : Nat) : BitVec 64 :=
  base + BitVec.ofNat 64 (recordSize * index)

def result (base : BitVec 64) (layout : Layout) (index : BitVec 64) : BitVec 64 :=
  ((layout.field index.toNat).map (recordAddress base)).getD 0

open EthLib.Serialization.Rlp (Item)

mutual

/-- A preorder decoder emits one ABI record for each node of the EthLib item. -/
def subtreeRecords : Item → Nat
  | .bytes _ => 1
  | .list children => 1 + childrenRecords children

def childrenRecords : List Item → Nat
  | [] => 0
  | child :: rest => subtreeRecords child + childrenRecords rest

end

def Layout.ofChildren (children : List Item) : Layout :=
  ⟨children.map subtreeRecords⟩

/-- Select the immediate child of an EthLib list, then return the address of its
root record in the native preorder array. An absent child has no address. -/
def ethlibAddress (base : BitVec 64) (decoded : Item) (index : BitVec 64) : BitVec 64 :=
  match decoded with
  | .bytes _ => 0
  | .list children =>
    (children[index.toNat]?.map fun _ =>
      recordAddress base (1 + ((children.take index.toNat).map subtreeRecords).sum)).getD 0

end Discv5.Reference.MsgField
