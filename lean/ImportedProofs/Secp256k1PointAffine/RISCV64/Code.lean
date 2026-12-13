import Proofs.P256ModPow.RISCVCode

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (Addr Reg)
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.P256.ModPow.RISCV64 (saves restores load store move)
open Crypto.AES128CTR.RISCV64 (aesCall)

private def little (size : Nat) (word : Nat) : Array UInt8 :=
  (List.range size).toArray.map fun i => UInt8.ofNat (word >>> (8 * i))

def instructions : List (Array UInt8) :=
  [little 2 0x7171, little 2 0xe086, little 2 0xe4a2, little 2 0xe8a6, little 2 0xecca,
   little 2 0xf0ce, little 2 0xf4d2, little 2 0xf8d6, little 2 0xfcda, little 2 0xe15e,
   little 2 0xe562, little 2 0xe966, little 2 0xed6a, little 2 0xf16e, little 2 0x84aa,
   little 2 0x892e, little 4 0x00000d97, little 4 0x788d8d93, little 2 0x4285,
   little 2 0xf016, little 2 0xf402, little 2 0xf802, little 2 0xfc02, little 2 0x850a,
   little 4 0x04090593, little 4 0x00001617, little 4 0x8c060613, little 2 0x86ee,
   little 4 0x05e000ef, little 2 0x8526, little 2 0x85ca, little 2 0x860a, little 2 0x86ee,
   little 4 0x122000ef, little 2 0x8526, little 2 0x85a6, little 2 0x1010, little 2 0x86ee,
   little 4 0x116000ef, little 4 0x02048513, little 4 0x02090593, little 2 0x860a,
   little 2 0x86ee, little 4 0x106000ef, little 4 0x02048513, little 4 0x02048593,
   little 2 0x1010, little 2 0x86ee, little 4 0x0f6000ef, little 2 0x6086, little 2 0x6426,
   little 2 0x64c6, little 2 0x6966, little 2 0x7986, little 2 0x7a26, little 2 0x7ac6,
   little 2 0x7b66, little 2 0x6b8a, little 2 0x6c2a, little 2 0x6cca, little 2 0x6d6a,
   little 2 0x7d8a, little 2 0x614d, little 2 0x8082]

def exponentiateOffset : Nat := 0xa0
def multiplyOffset : Nat := 0x170
def modulusOffset : Nat := 0x7a8
def exponentOffset : Nat := 0x8f8

def entry : List Op := [scalar (.addi 2 2 (-176#64)) 2] ++ saves ++
  [move 9 10, move 18 11, scalar (.auipc 27 0) 4, scalar (.addi 27 27 0x788) 4,
   scalar (.addi 5 0 1) 2, store 5 2 32 2, store 0 2 40 2, store 0 2 48 2, store 0 2 56 2,
   move 10 2, scalar (.addi 11 18 64) 4, scalar (.auipc 12 4096) 4,
   scalar (.addi 12 12 (-0x740#64)) 4, move 13 27]

def powerCall : Op := .core (aesCall 0x5e)

inductive ProductSite where
  | xProduct | xDecode | yProduct | yDecode

def ProductSite.prepare : ProductSite → List Op
  | .xProduct => [move 10 9, move 11 18, move 12 2, move 13 27]
  | .xDecode => [move 10 9, move 11 9, scalar (.addi 12 2 32) 2, move 13 27]
  | .yProduct => [scalar (.addi 10 9 32) 4, scalar (.addi 11 18 32) 4, move 12 2, move 13 27]
  | .yDecode => [scalar (.addi 10 9 32) 4, scalar (.addi 11 9 32) 4, scalar (.addi 12 2 32) 2, move 13 27]

def ProductSite.branchOffset : ProductSite → Nat
  | .xProduct => 0x4e
  | .xDecode => 0x5a
  | .yProduct => 0x6a
  | .yDecode => 0x7a

def ProductSite.call (site : ProductSite) : Op :=
  .core (aesCall (BitVec.ofNat 64 (multiplyOffset - site.branchOffset)))

def leave : List Op := restores ++ [scalar (.addi 2 2 176) 2, scalar .ret 2]

def operations : List Op :=
  entry ++ [powerCall] ++ (ProductSite.xProduct.prepare ++ [ProductSite.xProduct.call]) ++
  (ProductSite.xDecode.prepare ++ [ProductSite.xDecode.call]) ++
  (ProductSite.yProduct.prepare ++ [ProductSite.yProduct.call]) ++
  (ProductSite.yDecode.prepare ++ [ProductSite.yDecode.call]) ++ leave

def decodeChunk (bytes : Array UInt8) : Option Op :=
  Crypto.P256.ModPow.RISCV64.decodeChunk bytes

def decodeAt (off : Nat) : Option Op :=
  instructionAt (decodeSequence decodeChunk Op.width (byteLength instructions) 0 instructions) off

theorem image_extent : byteLength instructions = 156 := by decide +kernel
theorem exact_decode : instructions.mapM decodeChunk = some operations := by decide +kernel

theorem call_sites :
    decodeAt 0x42 = some powerCall ∧
    decodeAt 0x4e = some ProductSite.xProduct.call ∧
    decodeAt 0x5a = some ProductSite.xDecode.call ∧
    decodeAt 0x6a = some ProductSite.yProduct.call ∧
    decodeAt 0x7a = some ProductSite.yDecode.call := by decide +kernel

end Discv5.Imported.Secp256k1PointAffine.RISCV64
