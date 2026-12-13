import Proofs.P256ModPow.ARMCode
import Proofs.Poly1305.ARM64Replay

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Arm64 (Instr Reg)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.X25519.Mul.ARM64 (mov movz)
open Crypto.Poly1305.ARM64 (routineImage decodeAt checkStraightLine)

abbrev Word := BitVec 64

def modulusOffset : Nat := 0x5c8
def exponentOffset : Nat := 0x718
def exponentiateOffset : Nat := 0xc0
def multiplyOffset : Nat := 0x1a0

def entry : List Instr :=
  saveCode 96 ++
    [.addSubImm .W64 .SUB .sp .sp 64 false, mov .x19 .x0, mov .x20 .x1,
     .adr false .x28 0x5a0, address .x13 .sp 32, movz .x9 1,
     .stp .W64 .x9 .xzr (.Offset .x13 0), .stp .W64 .xzr .xzr (.Offset .x13 16),
     address .x0 .sp 0, address .x1 .x20 64, .adr false .x2 0x6d4, mov .x3 .x28]

inductive ProductSite where
  | xProduct | xDecode | yProduct | yDecode

def ProductSite.offset : ProductSite → Nat
  | .xProduct => 80
  | .xDecode => 100
  | .yProduct => 120
  | .yDecode => 140

def ProductSite.prepare : ProductSite → List Instr
  | .xProduct => [mov .x0 .x19, mov .x1 .x20, address .x2 .sp 0, mov .x3 .x28]
  | .xDecode => [mov .x0 .x19, mov .x1 .x19, address .x2 .sp 32, mov .x3 .x28]
  | .yProduct => [address .x0 .x19 32, address .x1 .x20 32, address .x2 .sp 0, mov .x3 .x28]
  | .yDecode => [address .x0 .x19 32, address .x1 .x19 32, address .x2 .sp 32, mov .x3 .x28]

def ProductSite.call (site : ProductSite) : Instr :=
  .bl (BitVec.ofNat 64 (multiplyOffset - (site.offset + 16)))

def exponentiateCall : Instr := .bl (BitVec.ofNat 64 (exponentiateOffset - 76))

def exit : List Instr := address .sp .sp 64 :: restoreCode 96

def words : List (BitVec 32) :=
  [0xa9ba7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9,
   0xa90573fb, 0xd10103ff, 0xaa0003f3, 0xaa0103f4, 0x10002d1c, 0x910083ed,
   0xd2800029, 0xa9007da9, 0xa9017dbf, 0x910003e0, 0x91010281, 0x100036a2,
   0xaa1c03e3, 0x9400001d, 0xaa1303e0, 0xaa1403e1, 0x910003e2, 0xaa1c03e3,
   0x94000050, 0xaa1303e0, 0xaa1303e1, 0x910083e2, 0xaa1c03e3, 0x9400004b,
   0x91008260, 0x91008281, 0x910003e2, 0xaa1c03e3, 0x94000046, 0x91008260,
   0x91008261, 0x910083e2, 0xaa1c03e3, 0x94000041, 0x910103ff, 0xa94573fb,
   0xa9446bf9, 0xa94363f7, 0xa9425bf5, 0xa94153f3, 0xa8c67bfd, 0xd65f03c0]

def instructions : List (Array UInt8) :=
  words.map fun word => (List.range 4).toArray.map fun i => UInt8.ofNat (word.toNat >>> (8 * i))

def affineImage := routineImage instructions

theorem entry_checked : checkStraightLine affineImage 0 entry = true := by decide +kernel

theorem exponentiate_checked : decodeAt affineImage 76 = some exponentiateCall := by decide +kernel

theorem ProductSite.prepare_checked (site : ProductSite) :
    checkStraightLine affineImage site.offset site.prepare = true := by
  cases site <;> decide +kernel

theorem ProductSite.call_checked (site : ProductSite) :
    decodeAt affineImage (site.offset + 16) = some site.call := by
  cases site <;> decide +kernel

theorem exit_checked : checkStraightLine affineImage 160 exit = true := by decide +kernel

end Discv5.Imported.Secp256k1PointAffine.ARM64
