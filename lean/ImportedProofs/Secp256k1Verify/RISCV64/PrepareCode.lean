import ImportedProofs.Secp256k1Verify.RISCV64.Publish

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (Addr Reg)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op scalar)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

def initializeScalarOne : List Op :=
  [scalar (.addi 5 0 1) 2, scalar (.store .double 5 2 0x300) 4,
    scalar (.store .double 0 2 0x308) 4, scalar (.store .double 0 2 0x310) 4,
    scalar (.store .double 0 2 0x318) 4]

def copyWord (base : Reg) (src dst : Addr) (storeWidth : Nat) : List Op :=
  [scalar (.load .double 5 base src) 4, scalar (.store .double 5 2 dst) storeWidth]

def copyRadixSquare : List Op :=
  (List.range 4).flatMap fun i => copyWord 25 (0x48 + BitVec.ofNat 64 (8 * i))
    (0x320 + BitVec.ofNat 64 (8 * i)) 4

def globalAddress (disp : Addr) : List Op :=
  [scalar (.auipc 6 0x1000) 4, scalar (.addi 6 6 disp) 4]

def copyGeneratorCoordinates : List Op :=
  globalAddress 0x31a ++
    (List.range 8).flatMap (fun i => copyWord 6 (BitVec.ofNat 64 (8 * i))
      (0x60 + BitVec.ofNat 64 (8 * i)) 2)

def copyGeneratorHeight : List Op :=
  globalAddress 0x212 ++
    (List.range 4).flatMap (fun i => copyWord 6 (0x28 + BitVec.ofNat 64 (8 * i))
      (0xa0 + BitVec.ofNat 64 (8 * i)) 2)

def prepareData : List Op :=
  initializeScalarOne ++ copyRadixSquare ++ copyGeneratorCoordinates ++ copyGeneratorHeight

theorem preparation_sites :
    checkFragment (images 0) .verify 0x53c initializeScalarOne = true ∧
    checkFragment (images 0) .verify 0x54e copyRadixSquare = true ∧
    checkFragment (images 0) .verify 0x56e copyGeneratorCoordinates = true ∧
    checkFragment (images 0) .verify 0x5a6 copyGeneratorHeight = true ∧
    checkFragment (images 0) .verify 0x53c prepareData = true := by decide +kernel

end Discv5.Imported.Secp256k1Verify.RISCV64
