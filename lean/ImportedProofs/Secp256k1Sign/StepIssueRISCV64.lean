import ImportedProofs.Secp256k1Sign.StepDispatchCodeRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

structure Issued (base : Word) (s t : CPU) : Prop where
  pc : t.pc = base+464
  cursor : t.reg 22 = s.reg 22 + sizeWord s
  stop : t.reg 23 = s.reg 23
  arg : t.reg 10 = s.reg 20
  event : t.reg 11 = s.reg 22
  saved : t.reg 25 = s.reg 22
  kind : t.reg 5 = kindWord s
  stack : t.reg 2 = s.reg 2
  node : t.reg 9 = s.reg 9
  memory : t.mem = s.mem
  args : ∀ r : Reg, 18 ≤ r.toNat → r.toNat < 22 → t.reg r = s.reg r

theorem issue_effect (s : CPU) (base : Word) (pc : s.pc = base+448) :
    Issued base s (execute (issue.map ordinary) s) := by
  change Issued base s (issue.foldl (fun u i => i.step u) s)
  constructor
  case args =>
    intro r lo hi
    simp [issue,Instruction.step,CPU.advance,CPU.put,CPU.reg,Vector.getElem_set]
    split_ifs <;> first | rfl | omega
  all_goals simp (config := {decide := true}) [issue,sizeWord,kindWord,Instruction.step,
    Width.load,CPU.advance,CPU.reg,CPU.put,pc,BitVec.add_assoc]

end Discv5.Step.RISCV64
