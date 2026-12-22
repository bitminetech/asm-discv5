import ImportedProofs.Secp256k1Sign.StepSelectRoute
import ImportedProofs.Secp256k1Sign.StepIssueRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def choicePC : Option Choice → Nat
  | some .packet => 464
  | some .peer => 476
  | some .query => 488
  | some .change => 504
  | none => 444

def routePC : Route → Nat
  | .packet => 470
  | .peer => 482
  | .query => 494
  | .record => 510
  | .skip => 444

def choiceDelta : Choice → Word
  | .packet => 10
  | .peer => 10
  | .query => 14
  | .change => (-62)

def choiceCode : Choice → List Instruction
  | .packet => chooseCode 1 10
  | .peer => chooseCode 2 10
  | .query => chooseCode 3 14
  | .change => changeCode

theorem choice_effect (s : CPU) (base : Word) (c : Choice)
    (pc : s.pc = base + BitVec.ofNat 64 (choicePC (some c))) :
    let u := execute ((choiceCode c).map ordinary) s
    u.pc = base + BitVec.ofNat 64
      (if c.bypass (s.reg 5) then choicePC c.next else routePC c.result) ∧
    u.reg 5 = s.reg 5 ∧ u.reg 10 = s.reg 10 ∧ u.reg 11 = s.reg 11 ∧ Kept s u := by
  rw [show execute ((choiceCode c).map ordinary) s =
    (choiceCode c).foldl (fun v i => i.step v) s from by cases c <;> rfl]
  cases c <;> simp (config := {decide := true}) [choiceCode,chooseCode,changeCode,
    Choice.bypass,Choice.value,choicePC,routePC,Choice.next,Choice.result,Instruction.step,
    Branch.taken,CPU.advance,CPU.reg,CPU.put,pc,BitVec.add_assoc,BitVec.ult,BitVec.lt_def]
  all_goals split <;> simp_all
  all_goals
    refine ⟨rfl,by simp [CPU.reg],by simp [CPU.reg],fun r hr => ?_⟩
    simp [CPU.reg,Vector.getElem_set]
    split_ifs <;> first | rfl | omega

end Discv5.Step.RISCV64
