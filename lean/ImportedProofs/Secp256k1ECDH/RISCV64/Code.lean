import ImportedProofs.Secp256k1PublicKey.RISCV64.Code

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

private def little (size word : Nat) : Array UInt8 :=
  (List.range size).toArray.map fun i => UInt8.ofNat (word >>> (8 * i))

def instructions : List (Array UInt8) :=
  [little 2 0x7165, little 2 0xf206, little 2 0xf622, little 2 0xfa26, little 2 0xfe4a,
   little 2 0xe2ce, little 2 0xe6d2, little 2 0xead6, little 2 0xeeda, little 2 0xf2de,
   little 2 0xf6e2, little 2 0xfae6, little 2 0xfeea, little 2 0xe36e, little 2 0x84ae,
   little 2 0x8932, little 2 0x85aa, little 2 0x1008, little 4 0x6cc010ef, little 4 0x2c051263,
   little 4 0x0004c883, little 2 0x08a2, little 4 0x0014cf83, little 4 0x01f8e8b3, little 2 0x08a2,
   little 4 0x0024cf83, little 4 0x01f8e8b3, little 2 0x08a2, little 4 0x0034cf83,
   little 4 0x01f8e8b3, little 2 0x08a2, little 4 0x0044cf83, little 4 0x01f8e8b3, little 2 0x08a2,
   little 4 0x0054cf83, little 4 0x01f8e8b3, little 2 0x08a2, little 4 0x0064cf83,
   little 4 0x01f8e8b3, little 2 0x08a2, little 4 0x0074cf83, little 4 0x01f8e8b3,
   little 4 0x0084c803, little 2 0x0822, little 4 0x0094cf83, little 4 0x01f86833, little 2 0x0822,
   little 4 0x00a4cf83, little 4 0x01f86833, little 2 0x0822, little 4 0x00b4cf83,
   little 4 0x01f86833, little 2 0x0822, little 4 0x00c4cf83, little 4 0x01f86833, little 2 0x0822,
   little 4 0x00d4cf83, little 4 0x01f86833, little 2 0x0822, little 4 0x00e4cf83,
   little 4 0x01f86833, little 2 0x0822, little 4 0x00f4cf83, little 4 0x01f86833,
   little 4 0x0104c783, little 2 0x07a2, little 4 0x0114cf83, little 4 0x01f7e7b3, little 2 0x07a2,
   little 4 0x0124cf83, little 4 0x01f7e7b3, little 2 0x07a2, little 4 0x0134cf83,
   little 4 0x01f7e7b3, little 2 0x07a2, little 4 0x0144cf83, little 4 0x01f7e7b3, little 2 0x07a2,
   little 4 0x0154cf83, little 4 0x01f7e7b3, little 2 0x07a2, little 4 0x0164cf83,
   little 4 0x01f7e7b3, little 2 0x07a2, little 4 0x0174cf83, little 4 0x01f7e7b3,
   little 4 0x0184c703, little 2 0x0722, little 4 0x0194cf83, little 4 0x01f76733, little 2 0x0722,
   little 4 0x01a4cf83, little 4 0x01f76733, little 2 0x0722, little 4 0x01b4cf83,
   little 4 0x01f76733, little 2 0x0722, little 4 0x01c4cf83, little 4 0x01f76733, little 2 0x0722,
   little 4 0x01d4cf83, little 4 0x01f76733, little 2 0x0722, little 4 0x01e4cf83,
   little 4 0x01f76733, little 2 0x0722, little 4 0x01f4cf83, little 4 0x01f76733,
   little 4 0x00002f17, little 4 0x66cf0f13, little 4 0x000f3303, little 4 0x006732b3,
   little 4 0x008f3303, little 4 0x0067b3b3, little 4 0x40678e33, little 4 0x005e3e33,
   little 4 0x01c3e2b3, little 4 0x010f3303, little 4 0x006833b3, little 4 0x40680e33,
   little 4 0x005e3e33, little 4 0x01c3e2b3, little 4 0x018f3303, little 4 0x0068b3b3,
   little 4 0x40688e33, little 4 0x005e3e33, little 4 0x01c3e2b3, little 4 0x00f76eb3,
   little 4 0x010eeeb3, little 4 0x011eeeb3, little 4 0x01d03eb3, little 4 0x01d2f2b3,
   little 2 0x4511, little 4 0x12028b63, little 2 0xe03a, little 2 0xe43e, little 2 0xe842,
   little 2 0xec46, little 2 0x0108, little 2 0x858a, little 2 0x1010, little 4 0x7f8010ef,
   little 2 0x1188, little 2 0x010c, little 4 0x5e1010ef, little 2 0x6292, little 4 0x0012f293,
   little 4 0x0022e293, little 4 0x00590023, little 2 0x770e, little 2 0x77ae, little 2 0x784e,
   little 2 0x78ee, little 4 0x0388df93, little 4 0x01f900a3, little 4 0x0308df93,
   little 4 0x01f90123, little 4 0x0288df93, little 4 0x01f901a3, little 4 0x0208df93,
   little 4 0x01f90223, little 4 0x0188df93, little 4 0x01f902a3, little 4 0x0108df93,
   little 4 0x01f90323, little 4 0x0088df93, little 4 0x01f903a3, little 4 0x0008df93,
   little 4 0x01f90423, little 4 0x03885f93, little 4 0x01f904a3, little 4 0x03085f93,
   little 4 0x01f90523, little 4 0x02885f93, little 4 0x01f905a3, little 4 0x02085f93,
   little 4 0x01f90623, little 4 0x01885f93, little 4 0x01f906a3, little 4 0x01085f93,
   little 4 0x01f90723, little 4 0x00885f93, little 4 0x01f907a3, little 4 0x00085f93,
   little 4 0x01f90823, little 4 0x0387df93, little 4 0x01f908a3, little 4 0x0307df93,
   little 4 0x01f90923, little 4 0x0287df93, little 4 0x01f909a3, little 4 0x0207df93,
   little 4 0x01f90a23, little 4 0x0187df93, little 4 0x01f90aa3, little 4 0x0107df93,
   little 4 0x01f90b23, little 4 0x0087df93, little 4 0x01f90ba3, little 4 0x0007df93,
   little 4 0x01f90c23, little 4 0x03875f93, little 4 0x01f90ca3, little 4 0x03075f93,
   little 4 0x01f90d23, little 4 0x02875f93, little 4 0x01f90da3, little 4 0x02075f93,
   little 4 0x01f90e23, little 4 0x01875f93, little 4 0x01f90ea3, little 4 0x01075f93,
   little 4 0x01f90f23, little 4 0x00875f93, little 4 0x01f90fa3, little 4 0x00075f93,
   little 4 0x03f90023, little 2 0x4501, little 2 0x7092, little 2 0x7432, little 2 0x74d2,
   little 2 0x7972, little 2 0x6996, little 2 0x6a36, little 2 0x6ad6, little 2 0x6b76,
   little 2 0x7b96, little 2 0x7c36, little 2 0x7cd6, little 2 0x7d76, little 2 0x6d9a,
   little 2 0x6159, little 2 0x8082]

def orderOffset : Nat := 0x27c0
def liftCall : Nat := 0x24
def liftOffset : Nat := 0x16f0
def peerBranch : Nat := 0x28
def validityBranch : Nat := 0x1b6
def mulCall : Nat := 0x1c8
def mulOffset : Nat := 0x19c0
def affineCall : Nat := 0x1d0
def affineOffset : Nat := 0x1fb0
def epilogue : Nat := 0x2ec
def returnOffset : Nat := 0x308

open Secp256k1PublicKey.RISCV64 (Op decodeChunk)

def flow (offset : Nat) : Op → Option Crypto.HMACSHA256.Flow
  | .core op => Crypto.X25519.Invert.RISCV64.flow offset op
  | .orImmediate .. => some .next
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)

def decoded := decodeSequence decodeChunk Op.width (byteLength instructions) 0 instructions
def decodeAt := instructionAt decoded

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem linked_layout :
    Crypto.Poly1305.linkedLayout decodeChunk Op.width flow 0 instructions
      [(liftCall, liftOffset), (mulCall, mulOffset), (affineCall, affineOffset)] returnOffset = true := by
  decide +kernel

end Discv5.Imported.Secp256k1ECDH.RISCV64
