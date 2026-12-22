import ImportedProofs.Secp256k1Sign.StepRangeRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def gateCode : List Instruction :=
  [⟨.addi 10 0 3,2⟩,⟨.branch .geu 22 23 288,4⟩]

theorem gate_decoded (l : LinkLayout) :
    (((sites l).drop 28).take 2).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      gateCode.map (some ∘ ordinary) := by cases l <;> decide +kernel

theorem gate_effect (s : CPU) (base : Word) (pc : s.pc = base+68) :
    let t := execute (gateCode.map ordinary) s
    t.pc = base + (if s.reg 23 ≤ s.reg 22 then 358 else 74) ∧
    t.reg 10 = 3 ∧ Kept s t := by
  change (let t := gateCode.foldl (fun u i => i.step u) s
          t.pc = _ ∧ t.reg 10 = _ ∧ Kept s t)
  simp (config := {decide := true}) [gateCode,Instruction.step,Branch.taken,
    CPU.advance,CPU.reg,CPU.put,pc,BitVec.add_assoc,BitVec.ult,BitVec.le_def]
  split <;> simp_all
  all_goals
    constructor
    · rfl
    · simp [CPU.reg]
    · simp [CPU.reg]
    · intro r hr
      simp [CPU.reg,Vector.getElem_set]
      split_ifs <;> first | rfl | omega

end Discv5.Step.RISCV64
