import ImportedProofs.Secp256k1Verify.X86_64.Publish

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Poly1305.X86_64 (loadWord)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

def storeImmediate (word off : Val) : Instr :=
  ⟨.mov .q (.mem {base := some .rsp, disp := off}) (.imm word), 12⟩

def initializeScalarOne : List Instr :=
  [storeImmediate 1 0x300, storeImmediate 0 0x308, storeImmediate 0 0x310, storeImmediate 0 0x318]

def copyWord (base : GPR) (src dst : Val) (loadWidth storeWidth : Nat) : List Instr :=
  [loadWord .rax base src loadWidth, storeWord .rax dst storeWidth]

def copyRadixSquare : List Instr :=
  (List.range 4).flatMap fun i => copyWord .r15 (0x48 + BitVec.ofNat 64 (8*i))
    (0x320 + BitVec.ofNat 64 (8*i)) 4 8

def globalAddress (disp : Val) : Instr := ⟨.lea .q .rdx {ripRel := true, disp := disp}, 7⟩

def copyGeneratorCoordinates : List Instr :=
  [globalAddress 0x16ab] ++
    (List.range 8).flatMap (fun i => copyWord .rdx (BitVec.ofNat 64 (8*i))
      (0x60 + BitVec.ofNat 64 (8*i)) (if i = 0 then 3 else 4) (if i < 4 then 5 else 8))

def copyGeneratorHeight : List Instr :=
  [globalAddress 0x1581] ++
    (List.range 4).flatMap (fun i => copyWord .rdx (0x28 + BitVec.ofNat 64 (8*i))
      (0xa0 + BitVec.ofNat 64 (8*i)) 4 8)

def prepareData : List Instr :=
  initializeScalarOne ++ copyRadixSquare ++ copyGeneratorCoordinates ++ copyGeneratorHeight

theorem preparation_sites :
    checkPath 0x186 initializeScalarOne = true ∧ checkPath 0x1b6 copyRadixSquare = true ∧
    checkPath 0x1e6 copyGeneratorCoordinates = true ∧ checkPath 0x240 copyGeneratorHeight = true ∧
    checkPath 0x186 prepareData = true := by decide +kernel

end Discv5.Imported.Secp256k1Verify.X86_64
