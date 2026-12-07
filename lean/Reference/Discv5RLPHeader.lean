import Reference.Discv5LogDistance
import Reference.Discv5StoreBE

namespace Discv5.RLPHeader

/-- The caller selects the RLP short-string or short-list tag. The helper writes a
header from the payload length alone. A canonical single-byte literal is selected by
the byte-string encoder before it calls this helper. -/
def ValidBase (base : BitVec 64) : Prop := base = 0x80#64 ∨ base = 0xc0#64

/-- The least number of bytes needed to represent the unsigned payload length. -/
def lengthBytes (length : BitVec 64) : Nat :=
  (Discv5.LogDistance.bitLength length + 7) / 8

def prefixByte (length base : BitVec 64) : BitVec 8 :=
  if length.toNat ≤ 55
    then BitVec.ofNat 8 (base.toNat + length.toNat)
    else BitVec.ofNat 8 (base.toNat + 55 + lengthBytes length)

def payload (length : BitVec 64) : List (BitVec 8) :=
  if length.toNat ≤ 55 then [] else Discv5.StoreBE.encode length (lengthBytes length)

/-- Exact bytes written, from the tag through any big-endian length bytes. -/
def reference (length base : BitVec 64) : List (BitVec 8) :=
  prefixByte length base :: payload length

end Discv5.RLPHeader
