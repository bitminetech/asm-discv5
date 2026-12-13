import Proofs.Poly1305.ARM64Replay

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

def words : List (BitVec 32) :=
  [0xa9ba7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9, 0xa90573fb, 0xd10483ff,
   0xaa0003f3, 0xaa0103f4, 0xa9402e6c, 0xa941266a, 0xdac00d29, 0xdac00d4a, 0xdac00d6b, 0xdac00d8c,
   0xd2800080, 0x1000db71, 0xa9403a2d, 0xa941422f, 0xeb0d013f, 0xfa0e015f, 0xfa0f017f, 0xfa10019f,
   0xaa0a012d, 0xaa0c016e, 0xaa0e01ad, 0x9a9f31ad, 0xb40005cd, 0x910003ef, 0xa90029e9, 0xa90131eb,
   0x1000dcd1, 0x9100022d, 0x910083ee, 0xa94029a9, 0xa94131ab, 0xa90029c9, 0xa90131cb, 0x9100822d,
   0x910103ee, 0xa94029a9, 0xa94131ab, 0xa90029c9, 0xa90131cb, 0x1000d4b1, 0x9100a22d, 0x910183ee,
   0xa94029a9, 0xa94131ab, 0xa90029c9, 0xa90131cb, 0x910203e0, 0x910003e1, 0x910083e2, 0x94000349,
   0x910383e0, 0x910203e1, 0x94000526, 0xf94083e9, 0x92400129, 0xb27f0129, 0x39000289, 0x910383ef,
   0xa94029e9, 0xa94131eb, 0x9100068f, 0xdac00d8d, 0xdac00d6e, 0xa90039ed, 0xdac00d4d, 0xdac00d2e,
   0xa90139ed, 0xd2800000, 0x910483ff, 0xa94573fb, 0xa9446bf9, 0xa94363f7, 0xa9425bf5, 0xa94153f3,
   0xa8c67bfd, 0xd65f03c0]

def instructions : List (Array UInt8) :=
  words.map fun word => (List.range 4).toArray.map fun i => UInt8.ofNat (word.toNat >>> (8 * i))

open Crypto.Poly1305.ARM64 (routineImage decodeAt)

def program := routineImage instructions

def decoded := (List.range instructions.length).map fun i => decodeAt program (4 * i)

def orderOffset : Nat := 0x1bb0
def generatorOffset : Nat := 0x1c18
def montgomeryOneOffset : Nat := 0x1b70
def mulCall : Nat := 0xdc
def mulOffset : Nat := 0xe00
def affineCall : Nat := 0xe8
def affineOffset : Nat := 0x1580
def validityBranch : Nat := 0x70
def epilogue : Nat := 0x128
def returnOffset : Nat := 0x144

theorem wrapper_decodes : decoded.all Option.isSome = true := by decide +kernel

end Discv5.Imported.Secp256k1PublicKey.ARM64
