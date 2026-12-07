import Init.Data.BitVec

namespace Discv5.IPLAN

/-- Address bytes 0–7 and 8–15 in little-endian endpoint memory order. -/
structure AddressBytes where
  first : BitVec 64
  last : BitVec 64

def AddressBytes.firstByte (a : AddressBytes) : BitVec 8 := a.first.extractLsb' 0 8
def AddressBytes.secondByte (a : AddressBytes) : BitVec 8 := a.first.extractLsb' 8 8
def AddressBytes.mappedFirst (a : AddressBytes) : BitVec 8 := a.last.extractLsb' 32 8
def AddressBytes.mappedSecond (a : AddressBytes) : BitVec 8 := a.last.extractLsb' 40 8

def ipv4LAN (first second : BitVec 8) : Bool :=
  first == 127 || first == 10 ||
  (first == 172 && decide (16 ≤ second.toNat ∧ second.toNat < 32)) ||
  (first == 192 && second == 168) ||
  (first == 169 && second == 254)

def ipv6LAN (a : AddressBytes) : Bool :=
  (a.first == 0#64 && a.last == 0x0100000000000000) ||
  (a.first == 0#64 && a.last.extractLsb' 0 32 == 0xffff0000 &&
    ipv4LAN a.mappedFirst a.mappedSecond) ||
  a.firstByte == 252 || a.firstByte == 253 ||
  (a.firstByte == 254 && decide (128 ≤ a.secondByte.toNat ∧ a.secondByte.toNat < 192))

/-- The public family field of a well-formed endpoint is 4 or 6. -/
def reference (family : BitVec 64) (a : AddressBytes) : BitVec 64 :=
  if (if family == 4 then ipv4LAN a.firstByte a.secondByte else ipv6LAN a) then 1 else 0

end Discv5.IPLAN
