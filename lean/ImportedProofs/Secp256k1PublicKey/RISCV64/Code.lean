import ImportedProofs.Secp256k1PointMul.RISCV64.Code

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

private def little (size word : Nat) : Array UInt8 :=
  (List.range size).toArray.map fun i => UInt8.ofNat (word >>> (8 * i))

def instructions : List (Array UInt8) :=
  [little 2 0x7165, little 2 0xf206, little 2 0xf622, little 2 0xfa26, little 2 0xfe4a,
   little 2 0xe2ce, little 2 0xe6d2, little 2 0xead6, little 2 0xeeda, little 2 0xf2de,
   little 2 0xf6e2, little 2 0xfae6, little 2 0xfeea, little 2 0xe36e, little 2 0x84aa,
   little 2 0x892e, little 4 0x0004c883, little 2 0x08a2, little 4 0x0014cf83, little 4 0x01f8e8b3,
   little 2 0x08a2, little 4 0x0024cf83, little 4 0x01f8e8b3, little 2 0x08a2, little 4 0x0034cf83,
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
   little 4 0x00003f17, little 4 0xc48f0f13, little 4 0x000f3303, little 4 0x006732b3,
   little 4 0x008f3303, little 4 0x0067b3b3, little 4 0x40678e33, little 4 0x005e3e33,
   little 4 0x01c3e2b3, little 4 0x010f3303, little 4 0x006833b3, little 4 0x40680e33,
   little 4 0x005e3e33, little 4 0x01c3e2b3, little 4 0x018f3303, little 4 0x0068b3b3,
   little 4 0x40688e33, little 4 0x005e3e33, little 4 0x01c3e2b3, little 4 0x00f76eb3,
   little 4 0x010eeeb3, little 4 0x011eeeb3, little 4 0x01d03eb3, little 4 0x01d2f2b3,
   little 2 0x4511, little 4 0x18028763, little 2 0xe03a, little 2 0xe43e, little 2 0xe842,
   little 2 0xec46, little 4 0x00003317, little 4 0xc4230313, little 4 0x00033283, little 2 0xf016,
   little 4 0x00833283, little 2 0xf416, little 4 0x01033283, little 2 0xf816, little 4 0x01833283,
   little 2 0xfc16, little 4 0x02033283, little 2 0xe096, little 4 0x02833283, little 2 0xe496,
   little 4 0x03033283, little 2 0xe896, little 4 0x03833283, little 2 0xec96, little 4 0x00003317,
   little 4 0xb3a30313, little 4 0x02833283, little 2 0xf096, little 4 0x03033283, little 2 0xf496,
   little 4 0x03833283, little 2 0xf896, little 4 0x04033283, little 2 0xfc96, little 2 0x0108,
   little 2 0x858a, little 2 0x1010, little 4 0x57d010ef, little 2 0x1188, little 2 0x010c,
   little 4 0x364020ef, little 2 0x6292, little 4 0x0012f293, little 4 0x0022e293,
   little 4 0x00590023, little 2 0x770e, little 2 0x77ae, little 2 0x784e, little 2 0x78ee,
   little 4 0x0388df93, little 4 0x01f900a3, little 4 0x0308df93, little 4 0x01f90123,
   little 4 0x0288df93, little 4 0x01f901a3, little 4 0x0208df93, little 4 0x01f90223,
   little 4 0x0188df93, little 4 0x01f902a3, little 4 0x0108df93, little 4 0x01f90323,
   little 4 0x0088df93, little 4 0x01f903a3, little 4 0x0008df93, little 4 0x01f90423,
   little 4 0x03885f93, little 4 0x01f904a3, little 4 0x03085f93, little 4 0x01f90523,
   little 4 0x02885f93, little 4 0x01f905a3, little 4 0x02085f93, little 4 0x01f90623,
   little 4 0x01885f93, little 4 0x01f906a3, little 4 0x01085f93, little 4 0x01f90723,
   little 4 0x00885f93, little 4 0x01f907a3, little 4 0x00085f93, little 4 0x01f90823,
   little 4 0x0387df93, little 4 0x01f908a3, little 4 0x0307df93, little 4 0x01f90923,
   little 4 0x0287df93, little 4 0x01f909a3, little 4 0x0207df93, little 4 0x01f90a23,
   little 4 0x0187df93, little 4 0x01f90aa3, little 4 0x0107df93, little 4 0x01f90b23,
   little 4 0x0087df93, little 4 0x01f90ba3, little 4 0x0007df93, little 4 0x01f90c23,
   little 4 0x03875f93, little 4 0x01f90ca3, little 4 0x03075f93, little 4 0x01f90d23,
   little 4 0x02875f93, little 4 0x01f90da3, little 4 0x02075f93, little 4 0x01f90e23,
   little 4 0x01875f93, little 4 0x01f90ea3, little 4 0x01075f93, little 4 0x01f90f23,
   little 4 0x00875f93, little 4 0x01f90fa3, little 4 0x00075f93, little 4 0x03f90023,
   little 2 0x4501, little 2 0x7092, little 2 0x7432, little 2 0x74d2, little 2 0x7972,
   little 2 0x6996, little 2 0x6a36, little 2 0x6ad6, little 2 0x6b76, little 2 0x7b96,
   little 2 0x7c36, little 2 0x7cd6, little 2 0x7d76, little 2 0x6d9a, little 2 0x6159,
   little 2 0x8082]

def orderOffset : Nat := 0x2d90
def generatorOffset : Nat := 0x2df8
def montgomeryOneOffset : Nat := 0x2d50
def mulCall : Nat := 0x214
def mulOffset : Nat := 0x1f90
def affineCall : Nat := 0x21c
def affineOffset : Nat := 0x2580
def validityBranch : Nat := 0x1aa
def epilogue : Nat := 0x338
def returnOffset : Nat := 0x354

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort (index)
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)

inductive Op where
  | core (op : Crypto.X25519.Invert.RISCV64.Op)
  | orImmediate (dst src : BitVec 5) (imm : BitVec 12)
  deriving DecidableEq

def Op.width : Op → Nat
  | .core op => op.width
  | .orImmediate .. => 4

def Op.step : Op → CPU → CPU
  | .core op, s => op.step s
  | .orImmediate dst src imm, s =>
      (s.advance 4).put dst (s.reg src ||| imm.signExtend 64)

def Op.accesses : Op → CPU → List Access
  | .core op, s => op.accesses s
  | .orImmediate .., s => [.fetch s.pc 4]

def decodeChunk (bytes : Array UInt8) : Option Op :=
  if bytes = #[0x93, 0xe2, 0x22, 0x00] then some (.orImmediate 5 5 2)
  else (Discv5.Imported.Secp256k1PointMul.RISCV64.decodeChunk bytes).map .core

def callerInstruction (decoded : Nat × LeanRV64D.instruction) : Option Op :=
  match decoded.2 with
  | .ITYPE (imm, src, dst, .ORI) => some (.orImmediate (index dst) (index src) imm)
  | _ => (Crypto.X25519.Invert.RISCV64.callerInstruction decoded).map .core

def decoded := instructions.map decodeChunk

def decodeAt (offset : Nat) : Option Op :=
  instructionAt (decodeSequence decodeChunk Op.width (byteLength instructions) 0 instructions) offset

theorem wrapper_decodes : decoded.all Option.isSome = true := by decide +kernel

end Discv5.Imported.Secp256k1PublicKey.RISCV64
