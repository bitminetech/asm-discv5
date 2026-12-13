import ImportedProofs.Secp256k1Verify.ARM64.Reduce

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (Instr Reg)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (movz)

set_option maxRecDepth 16000

def storeOne : List Instr :=
  [address .x13 .sp 768, movz .x9 1, .stp .W64 .x9 .xzr (.Offset .x13 0),
    .stp .W64 .xzr .xzr (.Offset .x13 16)]

def copyLimbs (destination source : Reg) (outputOffset inputOffset : Nat) : List Instr :=
  [address .x13 source inputOffset, address .x14 destination outputOffset,
    .ldp .W64 false .x9 .x10 (.Offset .x13 0), .ldp .W64 false .x11 .x12 (.Offset .x13 16),
    .stp .W64 .x9 .x10 (.Offset .x14 0), .stp .W64 .x11 .x12 (.Offset .x14 16)]

def copyOrderR2 : List Instr := address .x16 .sp 0 :: copyLimbs .x16 .x26 800 72

def copyGenerator : List Instr :=
  [.adr false .x17 0x11b0] ++ copyLimbs .sp .x17 96 0 ++ copyLimbs .sp .x17 128 32 ++
    [.adr false .x17 0x10ac] ++ copyLimbs .sp .x17 160 40

theorem hash_load_checked : checkStraightLine image 0xf0 (loadBE .x20) = true := by decide +kernel
theorem hash_save_checked : checkStraightLine image 0x130 (storeScalar 608) = true := by decide +kernel
theorem one_checked : checkStraightLine image 0x13c storeOne = true := by decide +kernel
theorem r2_checked : checkStraightLine image 0x14c copyOrderR2 = true := by decide +kernel
theorem generator_checked : checkStraightLine image 0x168 copyGenerator = true := by decide +kernel

end Discv5.Imported.Secp256k1Verify.ARM64
