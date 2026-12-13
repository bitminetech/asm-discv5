import ImportedProofs.Secp256k1LiftX.ARM64.Code
import Proofs.P256ModPow.ARMCode


namespace Discv5.Imported.Secp256k1Decompress.ARM64

def liftOffset : Nat := 0xad0
def affineOffset : Nat := 0x1430
def liftSite : Nat := 0x30
def affineSite : Nat := 0x40
def returnOffset : Nat := 0xb0

def words : List (BitVec 32) :=
  [0xa9ba7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9,
   0xa90573fb, 0xd10283ff, 0xaa0003f3, 0xaa0103f4, 0x910003e0, 0xaa1303e1,
   0x940002a8, 0xb5000300, 0x910183e0, 0x910003e1, 0x940004fc, 0x910183ef,
   0xa94029e9, 0xa94131eb, 0xdac00d8d, 0xdac00d6e, 0xa9003a8d, 0xdac00d4d,
   0xdac00d2e, 0xa9013a8d, 0x910203ef, 0xa94029e9, 0xa94131eb, 0x9100828f,
   0xdac00d8d, 0xdac00d6e, 0xa90039ed, 0xdac00d4d, 0xdac00d2e, 0xa90139ed,
   0xd2800000, 0x910283ff, 0xa94573fb, 0xa9446bf9, 0xa94363f7, 0xa9425bf5,
   0xa94153f3, 0xa8c67bfd, 0xd65f03c0]

open Crypto.Poly1305.ARM64 (routineImage decodeAt)

def instructions : List (Array UInt8) :=
  words.map fun word => (List.range 4).toArray.map fun i => UInt8.ofNat (word.toNat >>> (8 * i))

def image : BitVec 64 → Arm64.Program := routineImage instructions

theorem calls_checked :
    decodeAt image liftSite = some (.bl (BitVec.ofNat 64 (liftOffset - liftSite))) ∧
    decodeAt image affineSite = some (.bl (BitVec.ofNat 64 (affineOffset - affineSite))) :=
  by decide +kernel

open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov movz)

def setup : List Instr :=
  [.addSubImm .W64 .SUB .sp .sp 160 false, mov .x19 .x0, mov .x20 .x1,
   address .x0 .sp 0, mov .x1 .x19]

def entry : List Instr := saveCode 96 ++ setup

def rejectGate : Instr := .cbz .W64 true .x0 96

def prepareAffine : List Instr := [address .x0 .sp 96, address .x1 .sp 0]

def loadCoordinate (offset : Nat) : List Instr :=
  [address .x15 .sp offset, .ldp .W64 false .x9 .x10 (.Offset .x15 0),
   .ldp .W64 false .x11 .x12 (.Offset .x15 16)]

def storeCoordinate (destination : Arm64.Reg) : List Instr :=
  [.dataProc1 .W64 .REV .x13 .x12, .dataProc1 .W64 .REV .x14 .x11,
   .stp .W64 .x13 .x14 (.Offset destination 0),
   .dataProc1 .W64 .REV .x13 .x10, .dataProc1 .W64 .REV .x14 .x9,
   .stp .W64 .x13 .x14 (.Offset destination 16)]

def publish : List Instr :=
  loadCoordinate 96 ++ storeCoordinate .x20 ++ loadCoordinate 128 ++
    [address .x15 .x20 32] ++ storeCoordinate .x15 ++ [movz .x0 0]

def leave : List Instr := address .sp .sp 160 :: restoreCode 96

theorem entry_checked : checkStraightLine image 0 entry = true := by decide +kernel
theorem rejectGate_checked : decodeAt image 0x34 = some rejectGate := by decide +kernel
theorem prepareAffine_checked : checkStraightLine image 0x38 prepareAffine = true := by decide +kernel
theorem publish_checked : checkStraightLine image 0x44 publish = true := by decide +kernel
theorem leave_checked : checkStraightLine image 0x94 leave = true := by decide +kernel

end Discv5.Imported.Secp256k1Decompress.ARM64
