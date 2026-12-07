import EthLib.Serialization.Rlp.Encode

namespace Discv5.RLPHeader

open EthLib.Serialization

def readEthLib (result : Except Rlp.RlpError ByteArray) : Except Rlp.RlpError (List (BitVec 8)) :=
  result.map fun bytes => bytes.data.toList.map UInt8.toBitVec

/-- Native RLP tags select the upstream payload kind. A length held
in a 64-bit register is always within the upstream encoder's domain. -/
def ethlibReference (length tag : BitVec 64) : List (BitVec 8) :=
  let kind := if tag = 0xc0#64 then Rlp.PayloadKind.list else Rlp.PayloadKind.bytes
  (readEthLib (Rlp.lengthPrefix kind length.toNat)).toOption.getD []

end Discv5.RLPHeader
