import Reference.Discv5LoadBE

namespace Discv5.ItemUInt

structure Item where
  kind : BitVec 64
  length : BitVec 64
  payload : List (BitVec 8)

/-- Decode the representation once the RLP parser has classified the item and located
its payload. Empty bytes represent zero. A nonempty payload must have a nonzero
first byte and contain at most eight bytes. The item's original RLP prefix is
outside this function's input. -/
def reference (item : Option Item) : Option (BitVec 64) := do
  let item ← item
  if item.kind ≠ 1#64 ∨ 8 < item.length.toNat then none
  else if item.length = 0#64 then some 0#64
  else
    let first ← item.payload.head?
    if first = 0#8 then none
    else some (BitVec.ofNat 64 (Discv5.LoadBE.reference (item.payload.map UInt8.ofBitVec)))

end Discv5.ItemUInt
