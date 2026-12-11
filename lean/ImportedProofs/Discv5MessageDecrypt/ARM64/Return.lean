import ImportedProofs.Discv5MessageDecrypt.ARM64.Setup
import Proofs.HMACSHA256.ARM64Return

namespace Discv5.MessageDecrypt.ARM64

open Arm64

set_option maxRecDepth 8192
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (restoreCode restoreState return_code)
open Discv5.Model.Closer.ARM64 (compareFlags compare_zero)

def remapInstructions : List Instr :=
  [.addSubImm .W64 .SUBS .xzr .x0 3 false, .bCond .NE 8#64, .moveWide .W64 .MOVZ .x0 7 0]

def leaveInstructions : List Instr :=
  .addSubImm .W64 .ADD .sp .sp 1312 false :: restoreCode 96#64

theorem remap_decoded (calls : CallWords) :
    (((words calls).drop 39).take 3).map decode = remapInstructions.map some := by
  exact (show (((words ⟨0, 0⟩).drop 39).take 3).map decode = remapInstructions.map some from by
    decide +kernel)

theorem leave_decoded (calls : CallWords) :
    ((words calls).drop 42).map decode = leaveInstructions.map some := by
  exact (show ((words ⟨0, 0⟩).drop 42).map decode = leaveInstructions.map some from by
    decide +kernel)

def executeRemap (s : State) : State :=
  let compared := execInstWithSvc noSyscalls remapInstructions[0]! s
  let branch := execInstWithSvc noSyscalls remapInstructions[1]! compared
  if branch.pc = s.pc + 12#64 then branch else
    execInstWithSvc noSyscalls remapInstructions[2]! branch

theorem remap_effect (s : State) :
    executeRemap s =
      let checked := (s.setPState (compareFlags (s.readReg64 .x0) 3#64)).setPC (s.pc + 12#64)
      if s.readReg64 .x0 = 3#64 then checked.writeReg64 .x0 7#64 else checked := by
  let checked := (s.setPState (compareFlags (s.readReg64 .x0) 3#64))
  have cmp : execInstWithSvc noSyscalls remapInstructions[0]! s = checked.advancePC := rfl
  have br : execInstWithSvc noSyscalls remapInstructions[1]! checked.advancePC =
      if s.readReg64 .x0 = 3#64 then checked.setPC (s.pc + 8#64) else checked.setPC (s.pc + 12#64) := by
    change (if !checked.pstate.z then checked.advancePC.setPC (s.pc + 4#64 + 8#64)
      else checked.advancePC.advancePC) = _
    have zero : checked.pstate.z = decide (s.readReg64 .x0 = 3#64) := compare_zero _ _
    rw [zero]
    by_cases h : s.readReg64 .x0 = 3#64 <;>
      simp [h, State.advancePC, State.setPC, checked, BitVec.add_assoc]
  unfold executeRemap
  simp only [cmp, br]
  by_cases h : s.readReg64 .x0 = 3#64
  · have distinct : s.pc + 8#64 ≠ s.pc + 12#64 := by bv_omega
    simp [h, distinct, checked, remapInstructions, execInstWithSvc, execMoveWide,
      State.advancePC, State.setPC, State.writeReg64, State.writeReg, BitVec.add_assoc]
  · simp [h, checked, State.setPC]

def savedState (s : State) : State := (s.writeReg64 .sp (s.sp + 1312#64)).advancePC

theorem leave_effect (s : State) (aligned : (savedState s).spAligned = true)
    (stack : ∀ i : Fin 12, s.mem.canRead (s.sp + 1312#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded leaveInstructions s = restoreState (savedState s) 96#64 := by
  have add : execInstWithSvc noSyscalls (.addSubImm .W64 .ADD .sp .sp 1312 false) s = savedState s := by
    simp [execInstWithSvc, execAddSubImm, evalAddSub, savedState, State.readReg64, State.readReg,
      AddWithCarry64, State.writeReg, State.writeReg64, BitVec.add_comm, BitVec.setWidth_add _ _ (by decide : 64 ≤ 65)]
  change runDecoded (restoreCode 96#64)
    (execInstWithSvc noSyscalls (.addSubImm .W64 .ADD .sp .sp 1312 false) s) = _
  rw [add]
  exact return_code _ _ aligned stack

end Discv5.MessageDecrypt.ARM64
