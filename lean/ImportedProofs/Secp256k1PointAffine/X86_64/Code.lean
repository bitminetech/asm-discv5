import Proofs.P256ModPow.X86Equal
import Proofs.SHA512Block.X86SeedDecode

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.Poly1305.X86_64 (move)
open Crypto.P256.ModPow.X86_64 (stackChange)
open Crypto.P256.ModMul.X86_64 (pushCode)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)

def instructions : List (Array UInt8) :=
  [#[0x53], #[0x55], #[0x41, 0x54], #[0x41, 0x55], #[0x41, 0x56], #[0x41, 0x57],
   #[0x48, 0x83, 0xec, 0x48], #[0x48, 0x89, 0xfb], #[0x48, 0x89, 0xf5],
   #[0x4c, 0x8d, 0x3d, 0x0d, 0x06, 0x00, 0x00],
   #[0x48, 0xc7, 0x44, 0x24, 0x20, 0x01, 0x00, 0x00, 0x00],
   #[0x48, 0xc7, 0x44, 0x24, 0x28, 0x00, 0x00, 0x00, 0x00],
   #[0x48, 0xc7, 0x44, 0x24, 0x30, 0x00, 0x00, 0x00, 0x00],
   #[0x48, 0xc7, 0x44, 0x24, 0x38, 0x00, 0x00, 0x00, 0x00],
   #[0x48, 0x89, 0xe7], #[0x48, 0x8d, 0x75, 0x40], #[0x48, 0x8d, 0x15, 0x2b, 0x07, 0x00, 0x00],
   #[0x4c, 0x89, 0xf9], #[0xe8, 0x5b, 0x00, 0x00, 0x00],
   #[0x48, 0x89, 0xdf], #[0x48, 0x89, 0xee], #[0x48, 0x89, 0xe2], #[0x4c, 0x89, 0xf9],
   #[0xe8, 0x2a, 0x01, 0x00, 0x00], #[0x48, 0x89, 0xdf], #[0x48, 0x89, 0xde],
   #[0x48, 0x8d, 0x54, 0x24, 0x20], #[0x4c, 0x89, 0xf9], #[0xe8, 0x17, 0x01, 0x00, 0x00],
   #[0x48, 0x8d, 0x7b, 0x20], #[0x48, 0x8d, 0x75, 0x20], #[0x48, 0x89, 0xe2], #[0x4c, 0x89, 0xf9],
   #[0xe8, 0x04, 0x01, 0x00, 0x00], #[0x48, 0x8d, 0x7b, 0x20], #[0x48, 0x8d, 0x73, 0x20],
   #[0x48, 0x8d, 0x54, 0x24, 0x20], #[0x4c, 0x89, 0xf9], #[0xe8, 0xef, 0x00, 0x00, 0x00],
   #[0x48, 0x83, 0xc4, 0x48], #[0x41, 0x5f], #[0x41, 0x5e], #[0x41, 0x5d], #[0x41, 0x5c], #[0x5d],
   #[0x5b], #[0xc3]]

def exponentiateOffset : Nat := 0xb0
def multiplyOffset : Nat := 0x190
def modulusOffset : Nat := 0x628
def exponentOffset : Nat := 0x778

def leaq (dst src : GPR) (disp : Val) (length : Nat := 4) : Instr :=
  ⟨.lea .q dst {base := some src, disp}, length⟩

def ripLea (dst : GPR) (disp : Val) : Instr := ⟨.lea .q dst {ripRel := true, disp}, 7⟩

def writeOne (i : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 (32 + 8 * i)})
    (.imm (if i = 0 then 1 else 0)), 9⟩

def entry : List Instr := pushCode ++
  [stackChange .sub, move .rbx .rdi, move .rbp .rsi, ripLea .r15 0x60d] ++
  (List.range 4).map writeOne ++
  [move .rdi .rsp, leaq .rsi .rbp 64, ripLea .rdx 0x72b, move .rcx .r15]

def powerCall : Instr := ⟨.call (.rel 0x5b), 5⟩

inductive ProductSite where
  | xProduct | xDecode | yProduct | yDecode

def ProductSite.prepare : ProductSite → List Instr
  | .xProduct => [move .rdi .rbx, move .rsi .rbp, move .rdx .rsp, move .rcx .r15]
  | .xDecode => [move .rdi .rbx, move .rsi .rbx, leaq .rdx .rsp 32 5, move .rcx .r15]
  | .yProduct => [leaq .rdi .rbx 32, leaq .rsi .rbp 32, move .rdx .rsp, move .rcx .r15]
  | .yDecode => [leaq .rdi .rbx 32, leaq .rsi .rbx 32, leaq .rdx .rsp 32 5, move .rcx .r15]

def ProductSite.branchOffset : ProductSite → Nat
  | .xProduct => 0x61
  | .xDecode => 0x74
  | .yProduct => 0x87
  | .yDecode => 0x9c

def ProductSite.call (site : ProductSite) : Instr :=
  ⟨.call (.rel (BitVec.ofNat 64 (multiplyOffset - (site.branchOffset + 5)))), 5⟩

def leave : List Instr := returnCode 72 4

def operations : List Instr :=
  entry ++ [powerCall] ++ (ProductSite.xProduct.prepare ++ [ProductSite.xProduct.call]) ++
  (ProductSite.xDecode.prepare ++ [ProductSite.xDecode.call]) ++
  (ProductSite.yProduct.prepare ++ [ProductSite.yProduct.call]) ++
  (ProductSite.yDecode.prepare ++ [ProductSite.yDecode.call]) ++ leave

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  Crypto.SHA512Block.X86_64.seedDecode bytes <|> Crypto.P256.ModPow.X86_64.decodeChunk bytes

def decodeAt (off : Nat) : Option Instr :=
  instructionAt (decodeSequence decodeChunk Instr.len (byteLength instructions) 0 instructions) off

theorem image_extent : byteLength instructions = 176 := by decide +kernel
theorem exact_decode : instructions.mapM decodeChunk = some operations := by decide +kernel

theorem call_sites :
    decodeAt 0x50 = some powerCall ∧
    decodeAt 0x61 = some ProductSite.xProduct.call ∧
    decodeAt 0x74 = some ProductSite.xDecode.call ∧
    decodeAt 0x87 = some ProductSite.yProduct.call ∧
    decodeAt 0x9c = some ProductSite.yDecode.call := by decide +kernel

end Discv5.Imported.Secp256k1PointAffine.X86_64
