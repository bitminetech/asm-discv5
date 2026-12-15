import Proofs.Discv5ShellReceiveMacOSArm64Invocation
import Proofs.Discv5ShellReceiveMacOSArm64Cleanup
import Proofs.Discv5ActionARM64Scalar

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline

def callbackLoads : List Instr :=
  [.ldr .W64 .X64 false (.gpr 9) (.Offset .x0 56),
   .ldr .W32 .W32 false (.gpr 10) (.Offset .x0 0)]

def callbackRoute : Instr := .cbz .W64 false (.gpr 9) 20

def callbackSave : Instr := .stp .W64 (.gpr 10) .lr (.PreIndex .sp (-16))
def callbackFreeArg : Instr := .logicalShift .W64 .ORR .x0 .xzr (.gpr 9) .LSL 0

def callbackRestore : Instr := .ldp .W64 false (.gpr 10) .lr (.PostIndex .sp 16)
def callbackCloseArg : Instr := .logicalShift .W32 .ORR .x0 .xzr (.gpr 10) .LSL 0

theorem callback_bytes :
    ((Linked.words.drop (892 / 4)).take 9).map decode =
      callbackLoads.map some ++ [some callbackRoute, some callbackSave, some callbackFreeArg,
        some Linked.Boundary.free.instruction, some callbackRestore, some callbackCloseArg,
        some Linked.Boundary.close.instruction] := by decide +kernel

theorem callback_parcel (base : Address) (s : State)
    (bitmap : s.mem.canRead (s.readReg64 .x0 + 56) 8 = true)
    (queue : s.mem.canRead (s.readReg64 .x0) 4 = true) :
    let t := callbackLoads.foldl (fun t i => (linkedProgram base).evalInst i t) s
    t.pc = s.pc + 8 ∧ t.status = s.status ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.readReg64 (.gpr 9) = s.mem.read64 (s.readReg64 .x0 + 56) ∧
      t.readReg64 (.gpr 10) = (s.mem.read32 (s.readReg64 .x0)).zeroExtend 64 ∧
      t.readReg64 .lr = s.readReg64 .lr := by
  have first : (linkedProgram base).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset .x0 56)) s =
      (s.writeReg64 (.gpr 9) (s.mem.read64 (s.readReg64 .x0 + 56))).advancePC := by
    change (if !s.mem.canRead (s.readReg64 .x0 + 56) 8 then _ else _) = _
    rw [bitmap]
    rfl
  let u := (s.writeReg64 (.gpr 9) (s.mem.read64 (s.readReg64 .x0 + 56))).advancePC
  have second : (linkedProgram base).evalInst (.ldr .W32 .W32 false (.gpr 10) (.Offset .x0 0)) u =
      (u.writeReg32 (.gpr 10) (s.mem.read32 (s.readReg64 .x0))).advancePC := by
    change (if !s.mem.canRead (s.readReg64 .x0 + 0#64) 4 then _ else _) = _
    rw [BitVec.add_zero, queue]
    simp only [Bool.not_true, Bool.false_eq_true, if_false, Memory.readSized]
    simp [u, State.writeReg, State.writeReg64, State.readReg64, State.writeReg32,
      State.advancePC, RegFile.read, RegFile.write, BitVec.add_zero, BitVec.truncate,
      BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
  simp only [callbackLoads, List.foldl_cons, List.foldl_nil, first]
  rw [show (linkedProgram base).evalInst (.ldr .W32 .W32 false (.gpr 10) (.Offset .x0 0))
    ((s.writeReg64 (.gpr 9) (s.mem.read64 (s.readReg64 .x0 + 56))).advancePC) = _ from second]
  simp [u, State.writeReg64, State.writeReg32, State.readReg64, State.advancePC, RegFile.read,
    RegFile.write, BitVec.add_assoc, BitVec.reduceAdd]

theorem callback_route (base : Address) (s : State) :
    let t := (linkedProgram base).evalInst callbackRoute s
    t.pc = if s.readReg64 (.gpr 9) = 0 then s.pc + 20 else s.pc + 4 := by
  simp [callbackRoute, Program.evalInst, execInstWithSvc, State.readReg, State.setPC, State.advancePC]
  split <;> rfl

theorem callback_close_arg (base : Address) (s : State) :
    let t := (linkedProgram base).evalInst callbackCloseArg s
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.readReg64 .lr = s.readReg64 .lr ∧
      request (.common .closeQueue) t =
        .common (.close (UInt32.ofBitVec ((s.readReg64 (.gpr 10)).truncate 32))) := by
  simp [callbackCloseArg, Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical,
    shiftVal, shift32, State.writeReg, State.writeReg64, State.readReg, State.readReg64,
    State.readReg32, State.advancePC, RegFile.write, RegFile.read, request,
    BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]

def savedCallback (s : State) : State :=
  ((Discv5.Bucket.ARM64.savePair s (s.sp - 16#64) (.gpr 10) .lr).writeReg64 .sp (s.sp - 16#64)).advancePC

theorem callback_free_save (base : Address) (s : State)
    (aligned : s.spAligned = true)
    (fdSlot : s.mem.canWrite (s.sp - 16#64) 8 = true)
    (returnSlot : s.mem.canWrite (s.sp - 16#64 + 8) 8 = true) :
    let t := (linkedProgram base).evalInst callbackFreeArg ((linkedProgram base).evalInst callbackSave s)
    t.sp = s.sp - 16 ∧ t.mem = (savedCallback s).mem ∧ t.readReg64 .lr = s.readReg64 .lr ∧
      request (.common .releaseSet) t = .common (.release (s.readReg64 (.gpr 9))) := by
  have saved : (linkedProgram base).evalInst callbackSave s = savedCallback s := by
    change (if !s.spAligned then _ else _) = _
    rw [aligned]
    change (if !(s.mem.canWrite (s.sp + (-16#64)) 8 &&
        s.mem.canWrite (s.sp + (-16#64) + 8) 8) then _ else _) = _
    rw [← BitVec.sub_eq_add_neg, fdSlot, returnSlot]
    simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false]
    change ((Discv5.Bucket.ARM64.savePair s (s.sp + (-16#64)) (.gpr 10) .lr).writeReg64
      .sp (s.sp + (-16#64))).advancePC = _
    rw [← BitVec.sub_eq_add_neg]
    rfl
  rw [saved]
  have move := Discv5.Action.ARM64.move_gpr base (savedCallback s) .x0 (.gpr 9)
  change (linkedProgram base).evalInst callbackFreeArg (savedCallback s) = _ at move
  rw [move]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem callback_free_restore (base : Address) (s : State)
    (aligned : s.spAligned = true) (fdSlot : s.mem.canRead s.sp 8 = true)
    (returnSlot : s.mem.canRead (s.sp + 8) 8 = true) :
    let t := (linkedProgram base).evalInst callbackRestore s
    let u := (linkedProgram base).evalInst callbackCloseArg t
    u.sp = s.sp + 16 ∧ u.mem = s.mem ∧ u.readReg64 .lr = s.mem.read64 (s.sp + 8) ∧
      request (.common .closeQueue) u = .common (.close (UInt32.ofBitVec ((s.mem.read64 s.sp).truncate 32))) := by
  have restored : (linkedProgram base).evalInst callbackRestore s =
      (Discv5.Bucket.ARM64.loadPair (s.writeReg64 .sp (s.sp + 16)) s.sp (.gpr 10) .lr).advancePC := by
    change (if !s.spAligned then _ else _) = _
    rw [aligned]
    change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8) 8) then _ else _) = _
    rw [fdSlot, returnSlot]
    rfl
  have ⟨sameMem, sameSP, sameLink, closeFD⟩ := callback_close_arg base
    ((linkedProgram base).evalInst callbackRestore s)
  rw [restored] at sameMem sameSP sameLink closeFD ⊢
  exact ⟨sameSP, sameMem, sameLink, closeFD⟩

end Discv5.ShellReceive.MacOS.ARM64
