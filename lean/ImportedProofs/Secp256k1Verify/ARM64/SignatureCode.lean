import ImportedProofs.Secp256k1Verify.ARM64.SignatureLoad
import Proofs.P256PointLoad.ARMCoordinates

namespace Discv5.Imported.Secp256k1Verify.ARM64

set_option maxRecDepth 12000

open Arm64 (Instr Reg)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.P256.PointLoad.ARM64 (compareModulus)

def loadBound (source : Reg) : List Instr :=
  [.ldp .W64 false .x13 .x14 (.Offset source 0),
   .ldp .W64 false .x15 .x16 (.Offset source 16)]

def compareR : List Instr := loadBound .x26 ++ compareModulus

def rangeR : Instr := .bCond .CS 0x270

def storeScalar (offset : Nat) : List Instr :=
  [address .x15 .sp offset, .stp .W64 .x9 .x10 (.Offset .x15 0),
    .stp .W64 .x11 .x12 (.Offset .x15 16)]

def loadS : List Instr :=
  storeScalar 544 ++ [address .x15 .x21 32] ++ loadBE .x15 ++ testZero

def zeroS : Instr := .cbz .W64 false .x13 0x238

def compareLowS : List Instr :=
  [.addSubShift .W64 .SUBS .xzr .x13 .x9 .LSL 0,
   .addSubCarry .W64 .SUBS .xzr .x14 .x10,
   .addSubCarry .W64 .SUBS .xzr .x15 .x11,
   .addSubCarry .W64 .SUBS .xzr .x16 .x12]

def compareS : List Instr := [.adr false .x17 0x1334] ++ loadBound .x17 ++ compareLowS

def rangeS : Instr := .bCond .CC 0x218

theorem compareR_checked : checkStraightLine image 0x70 compareR = true := by decide +kernel
theorem rangeR_checked : Crypto.Poly1305.ARM64.decodeAt image 0x88 = some rangeR := by decide +kernel
theorem loadS_checked : checkStraightLine image 0x8c loadS = true := by decide +kernel
theorem zeroS_checked : Crypto.Poly1305.ARM64.decodeAt image 0xc0 = some zeroS := by decide +kernel
theorem compareS_checked : checkStraightLine image 0xc4 compareS = true := by decide +kernel
theorem rangeS_checked : Crypto.Poly1305.ARM64.decodeAt image 0xe0 = some rangeS := by decide +kernel

end Discv5.Imported.Secp256k1Verify.ARM64
