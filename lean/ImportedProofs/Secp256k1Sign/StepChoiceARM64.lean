import ImportedProofs.Secp256k1Sign.StepSelectRoute
import ImportedProofs.Secp256k1Sign.StepIssueARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

def choicePC : Option Choice → Nat
  | some .packet => 592
  | some .peer => 608
  | some .query => 624
  | some .change => 644
  | none => 560

def routePC : Route → Nat
  | .packet => 600
  | .peer => 616
  | .query => 632
  | .record => 652
  | .skip => 560

def choiceDelta : Choice → Word
  | .packet => 12
  | .peer => 12
  | .query => 16
  | .change => (-88)

def choiceCode : Choice → List Instr
  | .packet => chooseCode 1 12
  | .peer => chooseCode 2 12
  | .query => chooseCode 3 16
  | .change => changeCode

def choiceTest (c : Choice) : Test := if c = .change then .above else .different

theorem choice_effect (s : State) (base : Word) (c : Choice)
    (pc : s.pc = base + BitVec.ofNat 64 (choicePC (some c))) :
    let u := runDecoded (choiceCode c) s
    u.pc = base + BitVec.ofNat 64
      (if c.bypass (s.readReg64 .x9) then choicePC c.next else routePC c.result) ∧
    u.regs = s.regs ∧ u.sp = s.sp ∧ u.status = s.status ∧ u.mem = s.mem := by
  have test : runDecoded (choiceCode c) s =
      tested s (choiceTest c) (s.readReg64 .x9) c.value (choiceDelta c) := by
    have h := test_imm s (choiceTest c) .x9 (c.value.setWidth 12) (choiceDelta c)
    cases c <;> exact h
  have cond : (choiceTest c).taken (s.readReg64 .x9) c.value = c.bypass (s.readReg64 .x9) := by
    cases c <;> rfl
  rw [test]
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  simp only [tested,cond,State.setPC,pc,BitVec.add_assoc]
  split <;> cases c <;> rfl

end Discv5.Step.ARM64
