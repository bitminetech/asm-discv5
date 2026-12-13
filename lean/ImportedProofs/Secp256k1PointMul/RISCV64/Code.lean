import ImportedProofs.Secp256k1PointAdd.RISCV64.Code

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

private def little (size word : Nat) : Array UInt8 :=
  (List.range size).toArray.map fun i => UInt8.ofNat (word >>> (8 * i))

def instructions : List (Array UInt8) :=
  [little 2 0x7165, little 2 0xf206, little 2 0xf622, little 2 0xfa26, little 2 0xfe4a,
   little 2 0xe2ce, little 2 0xe6d2, little 2 0xead6, little 2 0xeeda, little 2 0xf2de,
   little 2 0xf6e2, little 2 0xfae6, little 2 0xfeea, little 2 0xe36e, little 2 0x84aa,
   little 2 0x892e, little 4 0x00001d97, little 4 0xd78d8d93, little 4 0x00063283,
   little 2 0xe196, little 4 0x00863283, little 2 0xe596, little 4 0x01063283, little 2 0xe996,
   little 4 0x01863283, little 2 0xed96, little 4 0x02063283, little 2 0xf196,
   little 4 0x02863283, little 2 0xf596, little 4 0x03063283, little 2 0xf996,
   little 4 0x03863283, little 2 0xfd96, little 4 0x04063283, little 2 0xe216,
   little 4 0x04863283, little 2 0xe616, little 4 0x05063283, little 2 0xea16,
   little 4 0x05863283, little 2 0xee16, little 2 0xe002, little 2 0xe402, little 2 0xe802,
   little 2 0xec02, little 4 0x028db283, little 2 0xf016, little 4 0x030db283, little 2 0xf416,
   little 4 0x038db283, little 2 0xf816, little 4 0x040db283, little 2 0xfc16, little 2 0xe082,
   little 2 0xe482, little 2 0xe882, little 2 0xec82, little 4 0x0ff00993, little 2 0x850a,
   little 2 0x858a, little 4 0x390000ef, little 2 0x1088, little 2 0x858a, little 2 0x0190,
   little 4 0x0b6000ef, little 4 0x0069d293, little 2 0x028e, little 2 0x92ca,
   little 4 0x0002b283, little 4 0x0132d2b3, little 4 0x0012f293, little 4 0x405002b3,
   little 2 0x4301, little 4 0x006103b3, little 4 0x0003be03, little 4 0x0603be83,
   little 4 0x01ceceb3, little 4 0x005efeb3, little 4 0x01de4e33, little 4 0x01c3b023,
   little 2 0x0321, little 4 0x06000f13, little 4 0xfde36fe3, little 2 0x19fd,
   little 4 0xfa09d6e3, little 2 0x6282, little 4 0x0054b023, little 2 0x62a2,
   little 4 0x0054b423, little 2 0x62c2, little 4 0x0054b823, little 2 0x62e2,
   little 4 0x0054bc23, little 2 0x7282, little 4 0x0254b023, little 2 0x72a2,
   little 4 0x0254b423, little 2 0x72c2, little 4 0x0254b823, little 2 0x72e2,
   little 4 0x0254bc23, little 2 0x6286, little 4 0x0454b023, little 2 0x62a6,
   little 4 0x0454b423, little 2 0x62c6, little 4 0x0454b823, little 2 0x62e6,
   little 4 0x0454bc23, little 2 0x7092, little 2 0x7432, little 2 0x74d2, little 2 0x7972,
   little 2 0x6996, little 2 0x6a36, little 2 0x6ad6, little 2 0x6b76, little 2 0x7b96,
   little 2 0x7c36, little 2 0x7cd6, little 2 0x7d76, little 2 0x6d9a, little 2 0x6159,
   little 2 0x8082]

def modulusOffset : Nat := 0xd98
def doubleOffset : Nat := 0x430
def doubleCall : Nat := 0xa0
def addOffset : Nat := 0x160
def addCall : Nat := 0xaa

open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)

def decodeChunk (bytes : Array UInt8) : Option Op :=
  if bytes = #[0xb3, 0xd2, 0x32, 0x01] then some (.shiftRight 5 5 19)
  else Discv5.Imported.Secp256k1PointAdd.RISCV64.decodeChunk bytes

def decodeAt (offset : Nat) : Option Op :=
  instructionAt (decodeSequence decodeChunk Op.width (byteLength instructions) 0 instructions) offset

def decoded := instructions.map decodeChunk

theorem wrapper_decodes : decoded.all Option.isSome = true := by decide +kernel

end Discv5.Imported.Secp256k1PointMul.RISCV64
