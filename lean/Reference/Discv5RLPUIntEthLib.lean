import Reference.Discv5RLPHeaderEthLib

namespace Discv5.RLPUInt

open EthLib.Serialization

/-- Encode the unsigned native word as EthLib's canonical RLP scalar. -/
def ethlibReference (value : BitVec 64) : List (BitVec 8) :=
  (Discv5.RLPHeader.readEthLib (Rlp.encode (.scalar value.toNat))).toOption.getD []

end Discv5.RLPUInt
