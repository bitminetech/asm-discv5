import ImportedProofs.Secp256k1Sign.StepCallRISCV64
import ImportedProofs.Secp256k1Sign.RecordLocalRISCV64
import Proofs.Discv5StepCapacity

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def fixedCode : List Instruction :=
  [⟨.addi 10 0 1,2⟩,⟨.load .double 5 21 0,4⟩,
   ⟨.addi 6 0 32768,2⟩,⟨.addi 7 6 24,4⟩,⟨.branch .ltu 5 7 160,4⟩]

def slotsCode : List Crypto.AES128CTR.RISCV64.Op :=
  [.core (.core (.core (.sub 5 5 7 false))),
   ordinary ⟨.srli 5 5 14,4⟩,ordinary ⟨.branch .ltu 5 24 148,4⟩]

theorem budget_decoded (l : LinkLayout) :
    (((sites l).drop 116).take 8).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      (fixedCode.map ordinary ++ slotsCode).map some := by
  cases l <;> decide +kernel

theorem supported (l : LinkLayout) : (sites l).all checkedOp = true := by
  cases l <;> decide +kernel

end Discv5.Step.RISCV64
