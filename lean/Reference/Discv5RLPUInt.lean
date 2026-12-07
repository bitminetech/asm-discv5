import Reference.Discv5RLPHeader

namespace Discv5.RLPUInt

abbrev lengthBytes := Discv5.RLPHeader.lengthBytes

/-- Zero is the empty string marker. Values from 1 through 127 are their
literal byte. A larger value starts with 0x80 plus the length of its
minimal unsigned big-endian representation. -/
def prefixByte (value : BitVec 64) : BitVec 8 :=
  if value = 0#64 then 0x80#8
  else if value.toNat < 128 then value.truncate 8
  else BitVec.ofNat 8 (128 + lengthBytes value)

def payload (value : BitVec 64) : List (BitVec 8) :=
  if value.toNat < 128 then [] else Discv5.StoreBE.encode value (lengthBytes value)

def reference (value : BitVec 64) : List (BitVec 8) := prefixByte value :: payload value

end Discv5.RLPUInt
