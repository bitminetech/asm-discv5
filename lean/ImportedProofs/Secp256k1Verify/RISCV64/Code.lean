import ImportedProofs.Secp256k1PointMul.RISCV64.Code
import Proofs.Poly1305.Layout

namespace Discv5.Imported.Secp256k1Verify.RISCV64

set_option maxRecDepth 24000
set_option maxHeartbeats 25000000

private def little (size word : Nat) : Array UInt8 :=
  (List.range size).toArray.map fun i => UInt8.ofNat (word >>> (8 * i))

def returnOffset : Nat := 0x74c

def orderRecordOffset : Nat := 0x1820

def generatorOffset : Nat := 0x1888

def fieldOneOffset : Nat := 0x17e0

def inverseExponentOffset : Nat := 0x1948

def halfOrderOffset : Nat := 0x1968

def callEdges : List (Nat × Int) :=
  [(0x4c, 0x750), (0x5ce, 0x1180), (0x5e0, 0x10b0), (0x5ec, 0x1180),
   (0x5f8, 0x1180), (0x604, 0x1180), (0x610, 0x1180), (0x61c, 0x1180),
   (0x628, 0x1180), (0x632, 0xa20), (0x63c, 0xa20), (0x646, 0xb80),
   (0x64e, 0x1010)]

def instructions : List (Array UInt8) :=
  [little 4 0xc5010113, little 4 0x34113023, little 4 0x34813423, little 4 0x34913823,
   little 4 0x35213c23, little 4 0x37313023, little 4 0x37413423, little 4 0x37513823,
   little 4 0x37613c23, little 4 0x39713023, little 4 0x39813423, little 4 0x39913823,
   little 4 0x39a13c23, little 4 0x3bb13023, little 2 0x84aa, little 2 0x892e,
   little 2 0x89b2, little 2 0x8a36, little 4 0x00001c97, little 4 0x7e0c8c93,
   little 2 0x850a, little 2 0x85a6, little 4 0x704000ef, little 4 0x6c051263,
   little 2 0x4a81, little 4 0x0009c883, little 2 0x08a2, little 4 0x0019cf83,
   little 4 0x01f8e8b3, little 2 0x08a2, little 4 0x0029cf83, little 4 0x01f8e8b3,
   little 2 0x08a2, little 4 0x0039cf83, little 4 0x01f8e8b3, little 2 0x08a2,
   little 4 0x0049cf83, little 4 0x01f8e8b3, little 2 0x08a2, little 4 0x0059cf83,
   little 4 0x01f8e8b3, little 2 0x08a2, little 4 0x0069cf83, little 4 0x01f8e8b3,
   little 2 0x08a2, little 4 0x0079cf83, little 4 0x01f8e8b3, little 4 0x0089c803,
   little 2 0x0822, little 4 0x0099cf83, little 4 0x01f86833, little 2 0x0822,
   little 4 0x00a9cf83, little 4 0x01f86833, little 2 0x0822, little 4 0x00b9cf83,
   little 4 0x01f86833, little 2 0x0822, little 4 0x00c9cf83, little 4 0x01f86833,
   little 2 0x0822, little 4 0x00d9cf83, little 4 0x01f86833, little 2 0x0822,
   little 4 0x00e9cf83, little 4 0x01f86833, little 2 0x0822, little 4 0x00f9cf83,
   little 4 0x01f86833, little 4 0x0109c783, little 2 0x07a2, little 4 0x0119cf83,
   little 4 0x01f7e7b3, little 2 0x07a2, little 4 0x0129cf83, little 4 0x01f7e7b3,
   little 2 0x07a2, little 4 0x0139cf83, little 4 0x01f7e7b3, little 2 0x07a2,
   little 4 0x0149cf83, little 4 0x01f7e7b3, little 2 0x07a2, little 4 0x0159cf83,
   little 4 0x01f7e7b3, little 2 0x07a2, little 4 0x0169cf83, little 4 0x01f7e7b3,
   little 2 0x07a2, little 4 0x0179cf83, little 4 0x01f7e7b3, little 4 0x0189c703,
   little 2 0x0722, little 4 0x0199cf83, little 4 0x01f76733, little 2 0x0722,
   little 4 0x01a9cf83, little 4 0x01f76733, little 2 0x0722, little 4 0x01b9cf83,
   little 4 0x01f76733, little 2 0x0722, little 4 0x01c9cf83, little 4 0x01f76733,
   little 2 0x0722, little 4 0x01d9cf83, little 4 0x01f76733, little 2 0x0722,
   little 4 0x01e9cf83, little 4 0x01f76733, little 2 0x0722, little 4 0x01f9cf83,
   little 4 0x01f76733, little 4 0x00f762b3, little 4 0x0102e2b3, little 4 0x0112e2b3,
   little 4 0x58028263, little 4 0x000cb303, little 4 0x006732b3, little 4 0x008cb303,
   little 4 0x0067b3b3, little 4 0x40678e33, little 4 0x005e3e33, little 4 0x01c3e2b3,
   little 4 0x010cb303, little 4 0x006833b3, little 4 0x40680e33, little 4 0x005e3e33,
   little 4 0x01c3e2b3, little 4 0x018cb303, little 4 0x0068b3b3, little 4 0x40688e33,
   little 4 0x005e3e33, little 4 0x01c3e2b3, little 4 0x52028e63, little 4 0x22e13023,
   little 4 0x22f13423, little 4 0x23013823, little 4 0x23113c23, little 4 0x0209c883,
   little 2 0x08a2, little 4 0x0219cf83, little 4 0x01f8e8b3, little 2 0x08a2,
   little 4 0x0229cf83, little 4 0x01f8e8b3, little 2 0x08a2, little 4 0x0239cf83,
   little 4 0x01f8e8b3, little 2 0x08a2, little 4 0x0249cf83, little 4 0x01f8e8b3,
   little 2 0x08a2, little 4 0x0259cf83, little 4 0x01f8e8b3, little 2 0x08a2,
   little 4 0x0269cf83, little 4 0x01f8e8b3, little 2 0x08a2, little 4 0x0279cf83,
   little 4 0x01f8e8b3, little 4 0x0289c803, little 2 0x0822, little 4 0x0299cf83,
   little 4 0x01f86833, little 2 0x0822, little 4 0x02a9cf83, little 4 0x01f86833,
   little 2 0x0822, little 4 0x02b9cf83, little 4 0x01f86833, little 2 0x0822,
   little 4 0x02c9cf83, little 4 0x01f86833, little 2 0x0822, little 4 0x02d9cf83,
   little 4 0x01f86833, little 2 0x0822, little 4 0x02e9cf83, little 4 0x01f86833,
   little 2 0x0822, little 4 0x02f9cf83, little 4 0x01f86833, little 4 0x0309c783,
   little 2 0x07a2, little 4 0x0319cf83, little 4 0x01f7e7b3, little 2 0x07a2,
   little 4 0x0329cf83, little 4 0x01f7e7b3, little 2 0x07a2, little 4 0x0339cf83,
   little 4 0x01f7e7b3, little 2 0x07a2, little 4 0x0349cf83, little 4 0x01f7e7b3,
   little 2 0x07a2, little 4 0x0359cf83, little 4 0x01f7e7b3, little 2 0x07a2,
   little 4 0x0369cf83, little 4 0x01f7e7b3, little 2 0x07a2, little 4 0x0379cf83,
   little 4 0x01f7e7b3, little 4 0x0389c703, little 2 0x0722, little 4 0x0399cf83,
   little 4 0x01f76733, little 2 0x0722, little 4 0x03a9cf83, little 4 0x01f76733,
   little 2 0x0722, little 4 0x03b9cf83, little 4 0x01f76733, little 2 0x0722,
   little 4 0x03c9cf83, little 4 0x01f76733, little 2 0x0722, little 4 0x03d9cf83,
   little 4 0x01f76733, little 2 0x0722, little 4 0x03e9cf83, little 4 0x01f76733,
   little 2 0x0722, little 4 0x03f9cf83, little 4 0x01f76733, little 4 0x00f762b3,
   little 4 0x0102e2b3, little 4 0x0112e2b3, little 4 0x3e028a63, little 4 0x00001f17,
   little 4 0x64af0f13, little 4 0x000f3303, little 4 0x00e332b3, little 4 0x008f3303,
   little 4 0x00f333b3, little 4 0x40f30e33, little 4 0x005e3e33, little 4 0x01c3e2b3,
   little 4 0x010f3303, little 4 0x010333b3, little 4 0x41030e33, little 4 0x005e3e33,
   little 4 0x01c3e2b3, little 4 0x018f3303, little 4 0x011333b3, little 4 0x41130e33,
   little 4 0x005e3e33, little 4 0x01c3e2b3, little 4 0x3a029263, little 4 0x24e13023,
   little 4 0x24f13423, little 4 0x25013823, little 4 0x25113c23, little 4 0x00094883,
   little 2 0x08a2, little 4 0x00194f83, little 4 0x01f8e8b3, little 2 0x08a2,
   little 4 0x00294f83, little 4 0x01f8e8b3, little 2 0x08a2, little 4 0x00394f83,
   little 4 0x01f8e8b3, little 2 0x08a2, little 4 0x00494f83, little 4 0x01f8e8b3,
   little 2 0x08a2, little 4 0x00594f83, little 4 0x01f8e8b3, little 2 0x08a2,
   little 4 0x00694f83, little 4 0x01f8e8b3, little 2 0x08a2, little 4 0x00794f83,
   little 4 0x01f8e8b3, little 4 0x00894803, little 2 0x0822, little 4 0x00994f83,
   little 4 0x01f86833, little 2 0x0822, little 4 0x00a94f83, little 4 0x01f86833,
   little 2 0x0822, little 4 0x00b94f83, little 4 0x01f86833, little 2 0x0822,
   little 4 0x00c94f83, little 4 0x01f86833, little 2 0x0822, little 4 0x00d94f83,
   little 4 0x01f86833, little 2 0x0822, little 4 0x00e94f83, little 4 0x01f86833,
   little 2 0x0822, little 4 0x00f94f83, little 4 0x01f86833, little 4 0x01094783,
   little 2 0x07a2, little 4 0x01194f83, little 4 0x01f7e7b3, little 2 0x07a2,
   little 4 0x01294f83, little 4 0x01f7e7b3, little 2 0x07a2, little 4 0x01394f83,
   little 4 0x01f7e7b3, little 2 0x07a2, little 4 0x01494f83, little 4 0x01f7e7b3,
   little 2 0x07a2, little 4 0x01594f83, little 4 0x01f7e7b3, little 2 0x07a2,
   little 4 0x01694f83, little 4 0x01f7e7b3, little 2 0x07a2, little 4 0x01794f83,
   little 4 0x01f7e7b3, little 4 0x01894703, little 2 0x0722, little 4 0x01994f83,
   little 4 0x01f76733, little 2 0x0722, little 4 0x01a94f83, little 4 0x01f76733,
   little 2 0x0722, little 4 0x01b94f83, little 4 0x01f76733, little 2 0x0722,
   little 4 0x01c94f83, little 4 0x01f76733, little 2 0x0722, little 4 0x01d94f83,
   little 4 0x01f76733, little 2 0x0722, little 4 0x01e94f83, little 4 0x01f76733,
   little 2 0x0722, little 4 0x01f94f83, little 4 0x01f76733, little 4 0x000cbf03,
   little 4 0x01e73eb3, little 4 0x41e702b3, little 4 0x008cbf03, little 4 0x01e7bfb3,
   little 4 0x41e78333, little 4 0x01d33f33, little 4 0x41d30333, little 4 0x01efeeb3,
   little 4 0x010cbf03, little 4 0x01e83fb3, little 4 0x41e803b3, little 4 0x01d3bf33,
   little 4 0x41d383b3, little 4 0x01efeeb3, little 4 0x018cbf03, little 4 0x01e8bfb3,
   little 4 0x41e88e33, little 4 0x01de3f33, little 4 0x41de0e33, little 4 0x01efeeb3,
   little 2 0x1efd, little 4 0x00e2cf33, little 4 0x01df7f33, little 4 0x01e74733,
   little 4 0x00f34f33, little 4 0x01df7f33, little 4 0x01e7c7b3, little 4 0x0103cf33,
   little 4 0x01df7f33, little 4 0x01e84833, little 4 0x011e4f33, little 4 0x01df7f33,
   little 4 0x01e8c8b3, little 4 0x26e13023, little 4 0x26f13423, little 4 0x27013823,
   little 4 0x27113c23, little 2 0x4285, little 4 0x30513023, little 4 0x30013423,
   little 4 0x30013823, little 4 0x30013c23, little 4 0x048cb283, little 4 0x32513023,
   little 4 0x050cb283, little 4 0x32513423, little 4 0x058cb283, little 4 0x32513823,
   little 4 0x060cb283, little 4 0x32513c23, little 4 0x00001317, little 4 0x31a30313,
   little 4 0x00033283, little 2 0xf096, little 4 0x00833283, little 2 0xf496,
   little 4 0x01033283, little 2 0xf896, little 4 0x01833283, little 2 0xfc96,
   little 4 0x02033283, little 2 0xe116, little 4 0x02833283, little 2 0xe516,
   little 4 0x03033283, little 2 0xe916, little 4 0x03833283, little 2 0xed16,
   little 4 0x00001317, little 4 0x21230313, little 4 0x02833283, little 2 0xf116,
   little 4 0x03033283, little 2 0xf516, little 4 0x03833283, little 2 0xf916,
   little 4 0x04033283, little 2 0xfd16, little 2 0x1588, little 2 0x048c,
   little 2 0x1610, little 2 0x86e6, little 4 0x3b3000ef, little 2 0x0508,
   little 2 0x158c, little 4 0x00001617, little 4 0x37260613, little 2 0x86e6,
   little 4 0x2d1000ef, little 2 0x1588, little 2 0x148c, little 2 0x1610,
   little 2 0x86e6, little 4 0x395000ef, little 2 0x1508, little 2 0x158c,
   little 2 0x0510, little 2 0x86e6, little 4 0x389000ef, little 2 0x1508,
   little 2 0x150c, little 2 0x0610, little 2 0x86e6, little 4 0x37d000ef,
   little 2 0x1588, little 2 0x140c, little 2 0x1610, little 2 0x86e6,
   little 4 0x371000ef, little 2 0x0588, little 2 0x158c, little 2 0x0510,
   little 2 0x86e6, little 4 0x365000ef, little 2 0x0588, little 2 0x058c,
   little 2 0x0610, little 2 0x86e6, little 4 0x359000ef, little 2 0x0188,
   little 2 0x150c, little 2 0x1090, little 4 0x3ee000ef, little 2 0x1208,
   little 2 0x058c, little 2 0x860a, little 4 0x3e4000ef, little 2 0x0308,
   little 2 0x018c, little 2 0x1210, little 4 0x53a000ef, little 2 0x1388,
   little 2 0x030c, little 4 0x1c3000ef, little 2 0x771e, little 2 0x77be,
   little 2 0x785e, little 2 0x78fe, little 4 0x000cbf03, little 4 0x01e73eb3,
   little 4 0x41e702b3, little 4 0x008cbf03, little 4 0x01e7bfb3, little 4 0x41e78333,
   little 4 0x01d33f33, little 4 0x41d30333, little 4 0x01efeeb3, little 4 0x010cbf03,
   little 4 0x01e83fb3, little 4 0x41e803b3, little 4 0x01d3bf33, little 4 0x41d383b3,
   little 4 0x01efeeb3, little 4 0x018cbf03, little 4 0x01e8bfb3, little 4 0x41e88e33,
   little 4 0x01de3f33, little 4 0x41de0e33, little 4 0x01efeeb3, little 2 0x1efd,
   little 4 0x00e2cf33, little 4 0x01df7f33, little 4 0x01e74733, little 4 0x00f34f33,
   little 4 0x01df7f33, little 4 0x01e7c7b3, little 4 0x0103cf33, little 4 0x01df7f33,
   little 4 0x01e84833, little 4 0x011e4f33, little 4 0x01df7f33, little 4 0x01e8c8b3,
   little 4 0x22013283, little 4 0x00574733, little 4 0x22813283, little 4 0x0057c7b3,
   little 4 0x23013283, little 4 0x00584833, little 4 0x23813283, little 4 0x0058c8b3,
   little 2 0x8f5d, little 4 0x01186833, little 4 0x01076733, little 4 0x00173a93,
   little 4 0x015a3023, little 2 0x4501, little 4 0x34013083, little 4 0x34813403,
   little 4 0x35013483, little 4 0x35813903, little 4 0x36013983, little 4 0x36813a03,
   little 4 0x37013a83, little 4 0x37813b03, little 4 0x38013b83, little 4 0x38813c03,
   little 4 0x39013c83, little 4 0x39813d03, little 4 0x3a013d83, little 4 0x3b010113,
   little 2 0x8082]

open Crypto.Keccak256 (byteLength decodeSequence instructionAt)

open Crypto.X25519.Invert.RISCV64 (Op flow)

def decodeChunk := Secp256k1PointMul.RISCV64.decodeChunk

def decoded := decodeSequence decodeChunk Op.width (byteLength instructions) 0 instructions
def decodeAt := instructionAt decoded

theorem linked_layout :
    Crypto.Poly1305.linkedLayout decodeChunk Op.width flow
      0 instructions callEdges returnOffset = true := by decide +kernel

end Discv5.Imported.Secp256k1Verify.RISCV64
