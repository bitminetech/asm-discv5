import ImportedProofs.Secp256k1Sign.StepGateRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def remainingCode : List Operation := [.core (.core (.core (.sub 5 23 22 false))),
  ordinary ⟨.addi 17 0 16,2⟩,ordinary ⟨.branch .ltu 5 17 450,4⟩]
def sizeCode : List Operation := [ordinary ⟨.load .double 6 22 0,4⟩,
  ordinary ⟨.addi 17 0 16,2⟩,ordinary ⟨.branch .ltu 6 17 440,4⟩]
def alignCode : List Operation :=
  [ordinary ⟨.andi 7 6 7,4⟩,ordinary ⟨.branch .ne 7 0 432,4⟩]
def boundCode : List Operation := [ordinary ⟨.branch .ltu 5 6 428,4⟩]
def kindCode : List Operation := [ordinary ⟨.load .double 7 22 8,4⟩]

theorem header_decoded (l : LinkLayout) :
    (((sites l).drop 30).take 10).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      (remainingCode ++ sizeCode ++ alignCode ++ boundCode ++ kindCode).map some := by
  cases l <;> decide +kernel

end Discv5.Step.RISCV64
