import ImportedProofs.Secp256k1Sign.StepPreflightRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def clockTest : List Instruction :=
  [⟨.load .double 5 18 0,4⟩,⟨.load .double 6 9 152,4⟩,⟨.branch .geu 5 6 6,4⟩]

def restorePrior : Instruction := ⟨.add 5 0 6,2⟩

def clockStores : List Instruction :=
  [⟨.store .double 5 9 152,4⟩,⟨.store .double 5 20 24,4⟩,
   ⟨.store .double 9 20 8,4⟩,⟨.store .double 21 20 16,4⟩,
   ⟨.add 10 0 9,2⟩,⟨.addi 11 18 8,4⟩]

theorem clock_decoded (l : LinkLayout) :
    (((sites l).drop 124).take 10).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      (clockTest ++ [restorePrior] ++ clockStores).map (some ∘ ordinary) := by
  cases l <;> decide +kernel

end Discv5.Step.RISCV64
