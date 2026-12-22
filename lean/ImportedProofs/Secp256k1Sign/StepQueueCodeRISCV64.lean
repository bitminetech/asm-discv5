import ImportedProofs.Secp256k1Sign.StepClockFetchRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def queueCode : List Instruction :=
  [⟨.addi 5 0 24,2⟩,⟨.store .double 5 21 8,4⟩,
   ⟨.store .double 0 21 16,4⟩] ++ rangeCode.take 2

theorem queue_decoded (l : LinkLayout) :
    (((sites l).drop 135).take 5).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      queueCode.map (some ∘ ordinary) := by cases l <;> decide +kernel

end Discv5.Step.RISCV64
