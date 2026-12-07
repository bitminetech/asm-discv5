import Reference.Discv5RLPHeader
import EthLib.Serialization.Rlp.Encode

namespace Discv5.RLPBytes

abbrev lengthBytes := Discv5.RLPHeader.lengthBytes

def header (length : BitVec 64) : List (BitVec 8) :=
  Discv5.RLPHeader.reference length 0x80#64

/-- RLP byte string encoding for an input whose length fits in the ABI's u64. -/
def reference (data : List (BitVec 8)) : List (BitVec 8) :=
  match data with
  | [byte] => if byte.toNat < 128 then [byte] else header 1#64 ++ [byte]
  | bytes => header (BitVec.ofNat 64 bytes.length) ++ bytes

/-- Convert between ISA bytes and EthLib bytes without changing byte order. -/
def ethlibEncode (data : List (BitVec 8)) : Except EthLib.Serialization.Rlp.RlpError (List (BitVec 8)) :=
  (EthLib.Serialization.Rlp.encodeBytes ⟨(data.map UInt8.ofBitVec).toArray⟩).map fun output =>
    output.data.toList.map UInt8.toBitVec

end Discv5.RLPBytes
