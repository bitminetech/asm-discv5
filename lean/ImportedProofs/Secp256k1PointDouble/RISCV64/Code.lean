import ImportedProofs.Secp256k1PointAffine.RISCV64.Code
import ImportedProofs.Secp256k1PointDouble.Plan

namespace Discv5.Imported.Secp256k1PointDouble.RISCV64

open Crypto.RISCV64 (Addr Reg)
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)
open Crypto.X25519.Invert.RISCV64 (Op scalar flow)
open Crypto.P256.ModPow.RISCV64 (load store move)
open Crypto.AES128CTR.RISCV64 (aesCall)

private def little (size : Nat) (word : Nat) : Array UInt8 :=
  (List.range size).toArray.map fun i => UInt8.ofNat (word >>> (8 * i))

def instructions : List (Array UInt8) :=
  [little 2 0x7165, little 2 0xf206, little 2 0xf622,
   little 2 0xfa26, little 2 0xfe4a, little 2 0xe2ce,
   little 2 0xe6d2, little 2 0xead6, little 2 0xeeda,
   little 2 0xf2de, little 2 0xf6e2, little 2 0xfae6,
   little 2 0xfeea, little 2 0xe36e, little 2 0x84aa,
   little 4 0x00001d97, little 4 0x94ad8d93, little 4 0x00001d17,
   little 4 0xa52d0d13, little 4 0x0005b283, little 2 0xe016,
   little 4 0x0085b283, little 2 0xe416, little 4 0x0105b283,
   little 2 0xe816, little 4 0x0185b283, little 2 0xec16,
   little 4 0x0205b283, little 2 0xf016, little 4 0x0285b283,
   little 2 0xf416, little 4 0x0305b283, little 2 0xf816,
   little 4 0x0385b283, little 2 0xfc16, little 4 0x0405b283,
   little 2 0xe096, little 4 0x0485b283, little 2 0xe496,
   little 4 0x0505b283, little 2 0xe896, little 4 0x0585b283,
   little 2 0xec96, little 2 0x1088, little 2 0x100c,
   little 2 0x1010, little 2 0x86ee, little 4 0x2b2000ef,
   little 2 0x0208, little 2 0x108c, little 2 0x1090,
   little 2 0x86ee, little 4 0x726000ef, little 2 0x0208,
   little 2 0x020c, little 2 0x0210, little 2 0x86ee,
   little 4 0x71a000ef, little 2 0x0208, little 2 0x020c,
   little 2 0x0210, little 2 0x86ee, little 4 0x70e000ef,
   little 2 0x0108, little 2 0x100c, little 2 0x0090,
   little 2 0x86ee, little 4 0x282000ef, little 2 0x1108,
   little 2 0x008c, little 2 0x0090, little 2 0x86ee,
   little 4 0x276000ef, little 2 0x1108, little 2 0x85ea,
   little 2 0x1110, little 2 0x86ee, little 4 0x26a000ef,
   little 2 0x0188, little 2 0x110c, little 2 0x0210,
   little 2 0x86ee, little 4 0x25e000ef, little 2 0x1188,
   little 2 0x108c, little 2 0x1110, little 2 0x86ee,
   little 4 0x6d2000ef, little 2 0x0208, little 2 0x010c,
   little 2 0x0210, little 2 0x86ee, little 4 0x246000ef,
   little 2 0x0108, little 2 0x110c, little 2 0x1110,
   little 2 0x86ee, little 4 0x6ba000ef, little 2 0x1108,
   little 2 0x010c, little 2 0x1110, little 2 0x86ee,
   little 4 0x6ae000ef, little 2 0x1088, little 2 0x108c,
   little 2 0x1110, little 2 0x86ee, little 4 0x792000ef,
   little 2 0x1188, little 2 0x108c, little 2 0x1190,
   little 2 0x86ee, little 4 0x216000ef, little 2 0x1188,
   little 2 0x018c, little 2 0x1190, little 2 0x86ee,
   little 4 0x68a000ef, little 2 0x0108, little 2 0x858a,
   little 2 0x1010, little 2 0x86ee, little 4 0x1fe000ef,
   little 2 0x0188, little 2 0x108c, little 2 0x0110,
   little 2 0x86ee, little 4 0x1f2000ef, little 2 0x0188,
   little 2 0x018c, little 2 0x0190, little 2 0x86ee,
   little 4 0x666000ef, little 2 0x628e, little 4 0x0054b023,
   little 2 0x62ae, little 4 0x0054b423, little 2 0x62ce,
   little 4 0x0054b823, little 2 0x62ee, little 4 0x0054bc23,
   little 2 0x728e, little 4 0x0254b023, little 2 0x72ae,
   little 4 0x0254b423, little 2 0x72ce, little 4 0x0254b823,
   little 2 0x72ee, little 4 0x0254bc23, little 2 0x6292,
   little 4 0x0454b023, little 2 0x62b2, little 4 0x0454b423,
   little 2 0x62d2, little 4 0x0454b823, little 2 0x62f2,
   little 4 0x0454bc23, little 2 0x7092, little 2 0x7432,
   little 2 0x74d2, little 2 0x7972, little 2 0x6996,
   little 2 0x6a36, little 2 0x6ad6, little 2 0x6b76,
   little 2 0x7b96, little 2 0x7c36, little 2 0x7cd6,
   little 2 0x7d76, little 2 0x6d9a, little 2 0x6159,
   little 2 0x8082]

def modulusOffset : Nat := 0x968
def b3Offset : Nat := 0xa78

def childOffset : Operation → Nat
  | .mul => 0x330
  | .add => 0x7b0
  | .sub => 0x8a0

def entry : List Op :=
  [scalar (.addi 2 2 (-0x190#64)) 2, store 1 2 0x120 2, store 8 2 0x128 2,
   store 9 2 0x130 2, store 18 2 0x138 2, store 19 2 0x140 2,
   store 20 2 0x148 2, store 21 2 0x150 2, store 22 2 0x158 2,
   store 23 2 0x160 2, store 24 2 0x168 2, store 25 2 0x170 2,
   store 26 2 0x178 2, store 27 2 0x180 2, move 9 10,
   scalar (.auipc 27 4096) 4, scalar (.addi 27 27 (-0x6b6#64)) 4, scalar (.auipc 26 4096) 4,
   scalar (.addi 26 26 (-0x5ae#64)) 4, load 5 11 0x0 4, store 5 2 0x0 2,
   load 5 11 0x8 4, store 5 2 0x8 2, load 5 11 0x10 4,
   store 5 2 0x10 2, load 5 11 0x18 4, store 5 2 0x18 2,
   load 5 11 0x20 4, store 5 2 0x20 2, load 5 11 0x28 4,
   store 5 2 0x28 2, load 5 11 0x30 4, store 5 2 0x30 2,
   load 5 11 0x38 4, store 5 2 0x38 2, load 5 11 0x40 4,
   store 5 2 0x40 2, load 5 11 0x48 4, store 5 2 0x48 2,
   load 5 11 0x50 4, store 5 2 0x50 2, load 5 11 0x58 4,
   store 5 2 0x58 2]

def body : List Op :=
  [scalar (.addi 10 2 0x60) 2, scalar (.addi 11 2 0x20) 2, scalar (.addi 12 2 0x20) 2,
   move 13 27, .core (aesCall 0x2b2), scalar (.addi 10 2 0x100) 2,
   scalar (.addi 11 2 0x60) 2, scalar (.addi 12 2 0x60) 2, move 13 27,
   .core (aesCall 0x726), scalar (.addi 10 2 0x100) 2, scalar (.addi 11 2 0x100) 2,
   scalar (.addi 12 2 0x100) 2, move 13 27, .core (aesCall 0x71a),
   scalar (.addi 10 2 0x100) 2, scalar (.addi 11 2 0x100) 2, scalar (.addi 12 2 0x100) 2,
   move 13 27, .core (aesCall 0x70e), scalar (.addi 10 2 0x80) 2,
   scalar (.addi 11 2 0x20) 2, scalar (.addi 12 2 0x40) 2, move 13 27,
   .core (aesCall 0x282), scalar (.addi 10 2 0xa0) 2, scalar (.addi 11 2 0x40) 2,
   scalar (.addi 12 2 0x40) 2, move 13 27, .core (aesCall 0x276),
   scalar (.addi 10 2 0xa0) 2, move 11 26, scalar (.addi 12 2 0xa0) 2,
   move 13 27, .core (aesCall 0x26a), scalar (.addi 10 2 0xc0) 2,
   scalar (.addi 11 2 0xa0) 2, scalar (.addi 12 2 0x100) 2, move 13 27,
   .core (aesCall 0x25e), scalar (.addi 10 2 0xe0) 2, scalar (.addi 11 2 0x60) 2,
   scalar (.addi 12 2 0xa0) 2, move 13 27, .core (aesCall 0x6d2),
   scalar (.addi 10 2 0x100) 2, scalar (.addi 11 2 0x80) 2, scalar (.addi 12 2 0x100) 2,
   move 13 27, .core (aesCall 0x246), scalar (.addi 10 2 0x80) 2,
   scalar (.addi 11 2 0xa0) 2, scalar (.addi 12 2 0xa0) 2, move 13 27,
   .core (aesCall 0x6ba), scalar (.addi 10 2 0xa0) 2, scalar (.addi 11 2 0x80) 2,
   scalar (.addi 12 2 0xa0) 2, move 13 27, .core (aesCall 0x6ae),
   scalar (.addi 10 2 0x60) 2, scalar (.addi 11 2 0x60) 2, scalar (.addi 12 2 0xa0) 2,
   move 13 27, .core (aesCall 0x792), scalar (.addi 10 2 0xe0) 2,
   scalar (.addi 11 2 0x60) 2, scalar (.addi 12 2 0xe0) 2, move 13 27,
   .core (aesCall 0x216), scalar (.addi 10 2 0xe0) 2, scalar (.addi 11 2 0xc0) 2,
   scalar (.addi 12 2 0xe0) 2, move 13 27, .core (aesCall 0x68a),
   scalar (.addi 10 2 0x80) 2, move 11 2, scalar (.addi 12 2 0x20) 2,
   move 13 27, .core (aesCall 0x1fe), scalar (.addi 10 2 0xc0) 2,
   scalar (.addi 11 2 0x60) 2, scalar (.addi 12 2 0x80) 2, move 13 27,
   .core (aesCall 0x1f2), scalar (.addi 10 2 0xc0) 2, scalar (.addi 11 2 0xc0) 2,
   scalar (.addi 12 2 0xc0) 2, move 13 27, .core (aesCall 0x666)]

def leave : List Op :=
  [load 5 2 0xc0 2, store 5 9 0x0 4, load 5 2 0xc8 2,
   store 5 9 0x8 4, load 5 2 0xd0 2, store 5 9 0x10 4,
   load 5 2 0xd8 2, store 5 9 0x18 4, load 5 2 0xe0 2,
   store 5 9 0x20 4, load 5 2 0xe8 2, store 5 9 0x28 4,
   load 5 2 0xf0 2, store 5 9 0x30 4, load 5 2 0xf8 2,
   store 5 9 0x38 4, load 5 2 0x100 2, store 5 9 0x40 4,
   load 5 2 0x108 2, store 5 9 0x48 4, load 5 2 0x110 2,
   store 5 9 0x50 4, load 5 2 0x118 2, store 5 9 0x58 4,
   load 1 2 0x120 2, load 8 2 0x128 2, load 9 2 0x130 2,
   load 18 2 0x138 2, load 19 2 0x140 2, load 20 2 0x148 2,
   load 21 2 0x150 2, load 22 2 0x158 2, load 23 2 0x160 2,
   load 24 2 0x168 2, load 25 2 0x170 2, load 26 2 0x178 2,
   load 27 2 0x180 2, scalar (.addi 2 2 0x190) 2, scalar .ret 2]

def code : List Op := entry ++ body ++ leave

def decodeChunk := Discv5.Imported.Secp256k1PointAffine.RISCV64.decodeChunk

def decodeAt (off : Nat) : Option Op :=
  instructionAt (decodeSequence decodeChunk Op.width (byteLength instructions) 0 instructions) off

def calls : List (Nat × Int) :=
  [(0x7e, 0x330), (0x8a, 0x7b0), (0x96, 0x7b0), (0xa2, 0x7b0),
   (0xae, 0x330), (0xba, 0x330), (0xc6, 0x330), (0xd2, 0x330),
   (0xde, 0x7b0), (0xea, 0x330), (0xf6, 0x7b0), (0x102, 0x7b0),
   (0x10e, 0x8a0), (0x11a, 0x330), (0x126, 0x7b0), (0x132, 0x330),
   (0x13e, 0x330), (0x14a, 0x7b0)]

theorem image_extent : byteLength instructions = 436 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem exact_decode : instructions.mapM decodeChunk = some code := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem linked_layout :
    Crypto.Poly1305.linkedLayout decodeChunk Op.width flow 0 instructions calls 434 = true := by
  decide +kernel

end Discv5.Imported.Secp256k1PointDouble.RISCV64
