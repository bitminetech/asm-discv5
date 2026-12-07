import EthLib.Serialization.Rlp.Scalar
import Reference.Discv5ItemUInt

namespace Discv5.ItemUInt

open EthLib.Serialization

/-- The descriptor selects a decoded byte string of at most eight bytes.
EthLib interprets that byte string as a canonical scalar. -/
def ethlibReference (item : Option Item) : Option (BitVec 64) := do
  let item ← item
  if item.kind ≠ 1#64 ∨ 8 < item.length.toNat then none
  else
    let bytes : ByteArray := ⟨(item.payload.map UInt8.ofBitVec).toArray⟩
    let value ← (Rlp.Item.bytes bytes).toScalar.toOption
    some (BitVec.ofNat 64 value)

end Discv5.ItemUInt
