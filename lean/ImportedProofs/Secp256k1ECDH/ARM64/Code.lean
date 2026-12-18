import Proofs.Poly1305.ARM64Replay

namespace Discv5.Imported.Secp256k1ECDH.ARM64

def words : List (BitVec 32) :=
  [0xa9ba7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9, 0xa90573fb, 0xd10483ff,
   0xaa0003f5, 0xaa0103f3, 0xaa0203f4, 0x910083e0, 0xaa1503e1, 0x94000277, 0xb50005a0, 0xa9402e6c,
   0xa941266a, 0xdac00d29, 0xdac00d4a, 0xdac00d6b, 0xdac00d8c, 0xd2800080, 0x1000ca51, 0xa9403a2d,
   0xa941422f, 0xeb0d013f, 0xfa0e015f, 0xfa0f017f, 0xfa10019f, 0xaa0a012d, 0xaa0c016e, 0xaa0e01ad,
   0x9a9f31ad, 0xb400034d, 0x910003ef, 0xa90029e9, 0xa90131eb, 0x910203e0, 0x910003e1, 0x910083e2,
   0x940002d4, 0x910383e0, 0x910203e1, 0x940004b1, 0xf94083e9, 0x92400129, 0xb27f0129, 0x39000289,
   0x910383ef, 0xa94029e9, 0xa94131eb, 0x9100068f, 0xdac00d8d, 0xdac00d6e, 0xa90039ed, 0xdac00d4d,
   0xdac00d2e, 0xa90139ed, 0xd2800000, 0x910483ff, 0xa94573fb, 0xa9446bf9, 0xa94363f7, 0xa9425bf5,
   0xa94153f3, 0xa8c67bfd, 0xd65f03c0]

def orderOffset : Nat := 0x19a0
def liftCall : Nat := 0x34
def liftOffset : Nat := 0xa10
def peerBranch : Nat := 0x38
def validityBranch : Nat := 0x84
def mulCall : Nat := 0xa0
def mulOffset : Nat := 0xbf0
def affineCall : Nat := 0xac
def affineOffset : Nat := 0x1370
def epilogue : Nat := 0xec
def returnOffset : Nat := 0x108

def instructions : List (Array UInt8) :=
  words.map fun word => (List.range 4).toArray.map fun i => UInt8.ofNat (word.toNat >>> (8 * i))

def program := Crypto.Poly1305.ARM64.routineImage instructions

open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Poly1305.ARM64 (flow)
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)

def decoded := decodeSequence decodeChunk (fun _ => 4) (byteLength instructions) 0 instructions
def decodeAt := instructionAt decoded

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem linked_layout :
    Crypto.Poly1305.linkedLayout decodeChunk (fun _ => 4) flow 0 instructions
      [(liftCall, liftOffset), (mulCall, mulOffset), (affineCall, affineOffset)] returnOffset = true := by
  decide +kernel

end Discv5.Imported.Secp256k1ECDH.ARM64
