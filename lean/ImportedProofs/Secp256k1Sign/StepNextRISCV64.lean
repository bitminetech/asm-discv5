import ImportedProofs.Secp256k1Sign.StepClassifyRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def nextCode : List Instruction :=
  [⟨.load .double 6 22 0,4⟩,⟨.add 22 22 6,2⟩,⟨.addi 24 24 1,2⟩,⟨.jump (-288),2⟩]

theorem next_decoded (l : LinkLayout) :
    (((sites l).drop 112).take 4).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      nextCode.map (some ∘ ordinary) := by cases l <;> decide +kernel

structure Advanced (s t : CPU) (base : Word) : Prop where
  pc : t.pc = base+68
  cursor : t.reg 22 = s.reg 22 + sizeWord s
  stop : t.reg 23 = s.reg 23
  counter : t.reg 24 = s.reg 24 + 1
  stack : t.reg 2 = s.reg 2
  node : t.reg 9 = s.reg 9
  args : ∀ r : Reg, 18 ≤ r.toNat → r.toNat < 22 → t.reg r = s.reg r
  memory : t.mem = s.mem

theorem next_effect (s : CPU) (base : Word) (pc : s.pc = base+348) :
    Advanced s (execute (nextCode.map ordinary) s) base := by
  change Advanced s (nextCode.foldl (fun u i => i.step u) s) base
  constructor
  case args =>
    intro r lo hi
    simp [nextCode,Instruction.step,CPU.advance,CPU.put,CPU.reg,Vector.getElem_set]
    split_ifs <;> first | rfl | omega
  all_goals simp (config := {decide := true}) [nextCode,sizeWord,Instruction.step,
    Width.load,CPU.advance,CPU.reg,CPU.put,pc,BitVec.add_assoc]

end Discv5.Step.RISCV64
