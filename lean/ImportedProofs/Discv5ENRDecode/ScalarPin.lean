import EthLib.Serialization.Rlp.Scalar
import Proofs.Discv5LoadBE

namespace Discv5.ENRDecode
open EthLib.Serialization.Rlp

/-- Both byte-order providers evaluate the same big-endian fold. This is
    needed when a caller links the packet reader and the ENR decoder. -/
theorem load_eq_ofBE (bytes : List UInt8) :
    Discv5.LoadBE.reference bytes = EthLib.Base.ByteOrder.ofBE bytes := by
  rw [Discv5.LoadBE.reference_foldl,EthLib.Base.ByteOrder.ofBE_eq_foldl]

theorem scalar_bytes (b : ByteArray) :
    (Item.bytes b).toScalar = if b.data.toList.head? = some 0 then
        .error .leadingZeroInScalar else .ok (EthLib.Base.ByteOrder.ofBE b.data.toList) := by
  rw [← load_eq_ofBE]
  rfl

end Discv5.ENRDecode
