import ImportedProofs.Secp256k1PointAffine.RISCV64.Code
import ImportedProofs.Secp256k1PointAdd.Plan

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Crypto.RISCV64 (Addr Reg)
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)
open Crypto.X25519.Invert.RISCV64 (Op scalar flow)
open Crypto.P256.ModPow.RISCV64 (load store move)
open Crypto.AES128CTR.RISCV64 (aesCall)

private def little (size : Nat) (word : Nat) : Array UInt8 :=
  (List.range size).toArray.map fun i => UInt8.ofNat (word >>> (8 * i))

def instructions : List (Array UInt8) :=
  [little 4 0xdd010113, little 2 0xe386, little 2 0xe7a2,
   little 2 0xeba6, little 2 0xefca, little 2 0xf3ce,
   little 2 0xf7d2, little 2 0xfbd6, little 2 0xffda,
   little 4 0x21713023, little 4 0x21813423, little 4 0x21913823,
   little 4 0x21a13c23, little 4 0x23b13023, little 2 0x84aa,
   little 4 0x00001d97, little 4 0xc0ed8d93, little 4 0x00001d17,
   little 4 0xd16d0d13, little 4 0x0005b283, little 2 0xe016,
   little 4 0x0085b283, little 2 0xe416, little 4 0x0105b283,
   little 2 0xe816, little 4 0x0185b283, little 2 0xec16,
   little 4 0x0205b283, little 2 0xf016, little 4 0x0285b283,
   little 2 0xf416, little 4 0x0305b283, little 2 0xf816,
   little 4 0x0385b283, little 2 0xfc16, little 4 0x0405b283,
   little 2 0xe096, little 4 0x0485b283, little 2 0xe496,
   little 4 0x0505b283, little 2 0xe896, little 4 0x0585b283,
   little 2 0xec96, little 4 0x00063283, little 2 0xf096,
   little 4 0x00863283, little 2 0xf496, little 4 0x01063283,
   little 2 0xf896, little 4 0x01863283, little 2 0xfc96,
   little 4 0x02063283, little 2 0xe116, little 4 0x02863283,
   little 2 0xe516, little 4 0x03063283, little 2 0xe916,
   little 4 0x03863283, little 2 0xed16, little 4 0x04063283,
   little 2 0xf116, little 4 0x04863283, little 2 0xf516,
   little 4 0x05063283, little 2 0xf916, little 4 0x05863283,
   little 2 0xfd16, little 2 0x0188, little 2 0x858a,
   little 2 0x1090, little 2 0x86ee, little 4 0x52e000ef,
   little 2 0x1188, little 2 0x100c, little 2 0x0110,
   little 2 0x86ee, little 4 0x522000ef, little 2 0x0208,
   little 2 0x008c, little 2 0x1110, little 2 0x86ee,
   little 4 0x516000ef, little 2 0x1208, little 2 0x858a,
   little 2 0x1010, little 2 0x86ee, little 4 0x18b000ef,
   little 2 0x0288, little 2 0x108c, little 2 0x0110,
   little 2 0x86ee, little 4 0x17f000ef, little 2 0x1208,
   little 2 0x120c, little 2 0x0290, little 2 0x86ee,
   little 4 0x4f2000ef, little 2 0x0288, little 2 0x018c,
   little 2 0x1190, little 2 0x86ee, little 4 0x167000ef,
   little 2 0x1208, little 2 0x120c, little 2 0x0290,
   little 2 0x86ee, little 4 0x24b000ef, little 2 0x0288,
   little 2 0x100c, little 2 0x0090, little 2 0x86ee,
   little 4 0x14f000ef, little 2 0x1288, little 2 0x010c,
   little 2 0x1110, little 2 0x86ee, little 4 0x143000ef,
   little 2 0x0288, little 2 0x028c, little 2 0x1290,
   little 2 0x86ee, little 4 0x4b6000ef, little 2 0x1288,
   little 2 0x118c, little 2 0x0210, little 2 0x86ee,
   little 4 0x12b000ef, little 2 0x0288, little 2 0x028c,
   little 2 0x1290, little 2 0x86ee, little 4 0x20f000ef,
   little 2 0x1288, little 2 0x858a, little 2 0x0090,
   little 2 0x86ee, little 4 0x113000ef, little 2 0x0308,
   little 2 0x108c, little 2 0x1110, little 2 0x86ee,
   little 4 0x107000ef, little 2 0x1288, little 2 0x128c,
   little 2 0x0310, little 2 0x86ee, little 4 0x47a000ef,
   little 2 0x0308, little 2 0x018c, little 2 0x0210,
   little 2 0x86ee, little 4 0x0ef000ef, little 2 0x0308,
   little 2 0x128c, little 2 0x0310, little 2 0x86ee,
   little 4 0x1d3000ef, little 2 0x1288, little 2 0x018c,
   little 2 0x0190, little 2 0x86ee, little 4 0x0d7000ef,
   little 2 0x0188, little 2 0x128c, little 2 0x0190,
   little 2 0x86ee, little 4 0x0cb000ef, little 2 0x0208,
   little 2 0x85ea, little 2 0x0210, little 2 0x86ee,
   little 4 0x43e000ef, little 2 0x1308, little 2 0x118c,
   little 2 0x0210, little 2 0x86ee, little 4 0x0b3000ef,
   little 2 0x1188, little 2 0x118c, little 2 0x0210,
   little 2 0x86ee, little 4 0x197000ef, little 2 0x0308,
   little 2 0x85ea, little 2 0x0310, little 2 0x86ee,
   little 4 0x41a000ef, little 2 0x1288, little 2 0x028c,
   little 2 0x0310, little 2 0x86ee, little 4 0x40e000ef,
   little 2 0x0208, little 2 0x120c, little 2 0x1190,
   little 2 0x86ee, little 4 0x402000ef, little 2 0x1288,
   little 2 0x020c, little 2 0x1290, little 2 0x86ee,
   little 4 0x167000ef, little 2 0x0308, little 2 0x030c,
   little 2 0x0190, little 2 0x86ee, little 4 0x3ea000ef,
   little 2 0x1188, little 2 0x118c, little 2 0x1310,
   little 2 0x86ee, little 4 0x3de000ef, little 2 0x0308,
   little 2 0x118c, little 2 0x0310, little 2 0x86ee,
   little 4 0x053000ef, little 2 0x0188, little 2 0x018c,
   little 2 0x1210, little 2 0x86ee, little 4 0x3c6000ef,
   little 2 0x1308, little 2 0x130c, little 2 0x0290,
   little 2 0x86ee, little 4 0x3ba000ef, little 2 0x1308,
   little 2 0x130c, little 2 0x0190, little 2 0x86ee,
   little 4 0x02f000ef, little 2 0x7296, little 4 0x0054b023,
   little 2 0x72b6, little 4 0x0054b423, little 2 0x72d6,
   little 4 0x0054b823, little 2 0x72f6, little 4 0x0054bc23,
   little 2 0x629a, little 4 0x0254b023, little 2 0x62ba,
   little 4 0x0254b423, little 2 0x62da, little 4 0x0254b823,
   little 2 0x62fa, little 4 0x0254bc23, little 2 0x729a,
   little 4 0x0454b023, little 2 0x72ba, little 4 0x0454b423,
   little 2 0x72da, little 4 0x0454b823, little 2 0x72fa,
   little 4 0x0454bc23, little 2 0x609e, little 2 0x643e,
   little 2 0x64de, little 2 0x697e, little 2 0x799e,
   little 2 0x7a3e, little 2 0x7ade, little 2 0x7b7e,
   little 4 0x20013b83, little 4 0x20813c03, little 4 0x21013c83,
   little 4 0x21813d03, little 4 0x22013d83, little 4 0x23010113,
   little 2 0x8082]

def modulusOffset : Nat := 0xc38
def b3Offset : Nat := 0xd48

def childOffset : Operation → Nat
  | .mul => 0x600
  | .add => 0xa80
  | .sub => 0xb70

def entry : List Op :=
  [scalar (.addi 2 2 (-0x230#64)) 4, store 1 2 0x1c0 2, store 8 2 0x1c8 2,
   store 9 2 0x1d0 2, store 18 2 0x1d8 2, store 19 2 0x1e0 2,
   store 20 2 0x1e8 2, store 21 2 0x1f0 2, store 22 2 0x1f8 2,
   store 23 2 0x200 4, store 24 2 0x208 4, store 25 2 0x210 4,
   store 26 2 0x218 4, store 27 2 0x220 4, move 9 10,
   scalar (.auipc 27 4096) 4, scalar (.addi 27 27 (-0x3f2#64)) 4, scalar (.auipc 26 4096) 4,
   scalar (.addi 26 26 (-0x2ea#64)) 4, load 5 11 0x0 4, store 5 2 0x0 2,
   load 5 11 0x8 4, store 5 2 0x8 2, load 5 11 0x10 4,
   store 5 2 0x10 2, load 5 11 0x18 4, store 5 2 0x18 2,
   load 5 11 0x20 4, store 5 2 0x20 2, load 5 11 0x28 4,
   store 5 2 0x28 2, load 5 11 0x30 4, store 5 2 0x30 2,
   load 5 11 0x38 4, store 5 2 0x38 2, load 5 11 0x40 4,
   store 5 2 0x40 2, load 5 11 0x48 4, store 5 2 0x48 2,
   load 5 11 0x50 4, store 5 2 0x50 2, load 5 11 0x58 4,
   store 5 2 0x58 2, load 5 12 0x0 4, store 5 2 0x60 2,
   load 5 12 0x8 4, store 5 2 0x68 2, load 5 12 0x10 4,
   store 5 2 0x70 2, load 5 12 0x18 4, store 5 2 0x78 2,
   load 5 12 0x20 4, store 5 2 0x80 2, load 5 12 0x28 4,
   store 5 2 0x88 2, load 5 12 0x30 4, store 5 2 0x90 2,
   load 5 12 0x38 4, store 5 2 0x98 2, load 5 12 0x40 4,
   store 5 2 0xa0 2, load 5 12 0x48 4, store 5 2 0xa8 2,
   load 5 12 0x50 4, store 5 2 0xb0 2, load 5 12 0x58 4,
   store 5 2 0xb8 2]

def body : List Op :=
  [scalar (.addi 10 2 0xc0) 2, move 11 2, scalar (.addi 12 2 0x60) 2,
   move 13 27, .core (aesCall 0x52e), scalar (.addi 10 2 0xe0) 2,
   scalar (.addi 11 2 0x20) 2, scalar (.addi 12 2 0x80) 2, move 13 27,
   .core (aesCall 0x522), scalar (.addi 10 2 0x100) 2, scalar (.addi 11 2 0x40) 2,
   scalar (.addi 12 2 0xa0) 2, move 13 27, .core (aesCall 0x516),
   scalar (.addi 10 2 0x120) 2, move 11 2, scalar (.addi 12 2 0x20) 2,
   move 13 27, .core (aesCall 0x98a), scalar (.addi 10 2 0x140) 2,
   scalar (.addi 11 2 0x60) 2, scalar (.addi 12 2 0x80) 2, move 13 27,
   .core (aesCall 0x97e), scalar (.addi 10 2 0x120) 2, scalar (.addi 11 2 0x120) 2,
   scalar (.addi 12 2 0x140) 2, move 13 27, .core (aesCall 0x4f2),
   scalar (.addi 10 2 0x140) 2, scalar (.addi 11 2 0xc0) 2, scalar (.addi 12 2 0xe0) 2,
   move 13 27, .core (aesCall 0x966), scalar (.addi 10 2 0x120) 2,
   scalar (.addi 11 2 0x120) 2, scalar (.addi 12 2 0x140) 2, move 13 27,
   .core (aesCall 0xa4a), scalar (.addi 10 2 0x140) 2, scalar (.addi 11 2 0x20) 2,
   scalar (.addi 12 2 0x40) 2, move 13 27, .core (aesCall 0x94e),
   scalar (.addi 10 2 0x160) 2, scalar (.addi 11 2 0x80) 2, scalar (.addi 12 2 0xa0) 2,
   move 13 27, .core (aesCall 0x942), scalar (.addi 10 2 0x140) 2,
   scalar (.addi 11 2 0x140) 2, scalar (.addi 12 2 0x160) 2, move 13 27,
   .core (aesCall 0x4b6), scalar (.addi 10 2 0x160) 2, scalar (.addi 11 2 0xe0) 2,
   scalar (.addi 12 2 0x100) 2, move 13 27, .core (aesCall 0x92a),
   scalar (.addi 10 2 0x140) 2, scalar (.addi 11 2 0x140) 2, scalar (.addi 12 2 0x160) 2,
   move 13 27, .core (aesCall 0xa0e), scalar (.addi 10 2 0x160) 2,
   move 11 2, scalar (.addi 12 2 0x40) 2, move 13 27,
   .core (aesCall 0x912), scalar (.addi 10 2 0x180) 2, scalar (.addi 11 2 0x60) 2,
   scalar (.addi 12 2 0xa0) 2, move 13 27, .core (aesCall 0x906),
   scalar (.addi 10 2 0x160) 2, scalar (.addi 11 2 0x160) 2, scalar (.addi 12 2 0x180) 2,
   move 13 27, .core (aesCall 0x47a), scalar (.addi 10 2 0x180) 2,
   scalar (.addi 11 2 0xc0) 2, scalar (.addi 12 2 0x100) 2, move 13 27,
   .core (aesCall 0x8ee), scalar (.addi 10 2 0x180) 2, scalar (.addi 11 2 0x160) 2,
   scalar (.addi 12 2 0x180) 2, move 13 27, .core (aesCall 0x9d2),
   scalar (.addi 10 2 0x160) 2, scalar (.addi 11 2 0xc0) 2, scalar (.addi 12 2 0xc0) 2,
   move 13 27, .core (aesCall 0x8d6), scalar (.addi 10 2 0xc0) 2,
   scalar (.addi 11 2 0x160) 2, scalar (.addi 12 2 0xc0) 2, move 13 27,
   .core (aesCall 0x8ca), scalar (.addi 10 2 0x100) 2, move 11 26,
   scalar (.addi 12 2 0x100) 2, move 13 27, .core (aesCall 0x43e),
   scalar (.addi 10 2 0x1a0) 2, scalar (.addi 11 2 0xe0) 2, scalar (.addi 12 2 0x100) 2,
   move 13 27, .core (aesCall 0x8b2), scalar (.addi 10 2 0xe0) 2,
   scalar (.addi 11 2 0xe0) 2, scalar (.addi 12 2 0x100) 2, move 13 27,
   .core (aesCall 0x996), scalar (.addi 10 2 0x180) 2, move 11 26,
   scalar (.addi 12 2 0x180) 2, move 13 27, .core (aesCall 0x41a),
   scalar (.addi 10 2 0x160) 2, scalar (.addi 11 2 0x140) 2, scalar (.addi 12 2 0x180) 2,
   move 13 27, .core (aesCall 0x40e), scalar (.addi 10 2 0x100) 2,
   scalar (.addi 11 2 0x120) 2, scalar (.addi 12 2 0xe0) 2, move 13 27,
   .core (aesCall 0x402), scalar (.addi 10 2 0x160) 2, scalar (.addi 11 2 0x100) 2,
   scalar (.addi 12 2 0x160) 2, move 13 27, .core (aesCall 0x966),
   scalar (.addi 10 2 0x180) 2, scalar (.addi 11 2 0x180) 2, scalar (.addi 12 2 0xc0) 2,
   move 13 27, .core (aesCall 0x3ea), scalar (.addi 10 2 0xe0) 2,
   scalar (.addi 11 2 0xe0) 2, scalar (.addi 12 2 0x1a0) 2, move 13 27,
   .core (aesCall 0x3de), scalar (.addi 10 2 0x180) 2, scalar (.addi 11 2 0xe0) 2,
   scalar (.addi 12 2 0x180) 2, move 13 27, .core (aesCall 0x852),
   scalar (.addi 10 2 0xc0) 2, scalar (.addi 11 2 0xc0) 2, scalar (.addi 12 2 0x120) 2,
   move 13 27, .core (aesCall 0x3c6), scalar (.addi 10 2 0x1a0) 2,
   scalar (.addi 11 2 0x1a0) 2, scalar (.addi 12 2 0x140) 2, move 13 27,
   .core (aesCall 0x3ba), scalar (.addi 10 2 0x1a0) 2, scalar (.addi 11 2 0x1a0) 2,
   scalar (.addi 12 2 0xc0) 2, move 13 27, .core (aesCall 0x82e)]

def leave : List Op :=
  [load 5 2 0x160 2, store 5 9 0x0 4, load 5 2 0x168 2,
   store 5 9 0x8 4, load 5 2 0x170 2, store 5 9 0x10 4,
   load 5 2 0x178 2, store 5 9 0x18 4, load 5 2 0x180 2,
   store 5 9 0x20 4, load 5 2 0x188 2, store 5 9 0x28 4,
   load 5 2 0x190 2, store 5 9 0x30 4, load 5 2 0x198 2,
   store 5 9 0x38 4, load 5 2 0x1a0 2, store 5 9 0x40 4,
   load 5 2 0x1a8 2, store 5 9 0x48 4, load 5 2 0x1b0 2,
   store 5 9 0x50 4, load 5 2 0x1b8 2, store 5 9 0x58 4,
   load 1 2 0x1c0 2, load 8 2 0x1c8 2, load 9 2 0x1d0 2,
   load 18 2 0x1d8 2, load 19 2 0x1e0 2, load 20 2 0x1e8 2,
   load 21 2 0x1f0 2, load 22 2 0x1f8 2, load 23 2 0x200 4,
   load 24 2 0x208 4, load 25 2 0x210 4, load 26 2 0x218 4,
   load 27 2 0x220 4, scalar (.addi 2 2 0x230) 4, scalar .ret 2]

def code : List Op := entry ++ body ++ leave

def decodeChunk := Discv5.Imported.Secp256k1PointAffine.RISCV64.decodeChunk

def decodeAt (off : Nat) : Option Op :=
  instructionAt (decodeSequence decodeChunk Op.width (byteLength instructions) 0 instructions) off

def calls : List (Nat × Int) :=
  [(0xd2, 0x600), (0xde, 0x600), (0xea, 0x600), (0xf6, 0xa80),
   (0x102, 0xa80), (0x10e, 0x600), (0x11a, 0xa80), (0x126, 0xb70),
   (0x132, 0xa80), (0x13e, 0xa80), (0x14a, 0x600), (0x156, 0xa80),
   (0x162, 0xb70), (0x16e, 0xa80), (0x17a, 0xa80), (0x186, 0x600),
   (0x192, 0xa80), (0x19e, 0xb70), (0x1aa, 0xa80), (0x1b6, 0xa80),
   (0x1c2, 0x600), (0x1ce, 0xa80), (0x1da, 0xb70), (0x1e6, 0x600),
   (0x1f2, 0x600), (0x1fe, 0x600), (0x20a, 0xb70), (0x216, 0x600),
   (0x222, 0x600), (0x22e, 0xa80), (0x23a, 0x600), (0x246, 0x600),
   (0x252, 0xa80)]

theorem image_extent : byteLength instructions = 712 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem exact_decode : instructions.mapM decodeChunk = some code := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem linked_layout :
    Crypto.Poly1305.linkedLayout decodeChunk Op.width flow 0 instructions calls 710 = true := by
  decide +kernel

end Discv5.Imported.Secp256k1PointAdd.RISCV64
