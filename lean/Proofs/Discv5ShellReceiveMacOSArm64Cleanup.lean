import Proofs.Discv5ShellReceiveMacOSArm64Blocks
import Proofs.Discv5ShellReceiveMacOSArm64Segment

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline

def installThread (s : State) : State :=
  (s.setMem (s.mem.write64 (s.sp + 256) (s.readReg64 .x0))).advancePC

def installCallback (s : State) : State :=
  ((installThread s).writeReg64 (.gpr 9) (s.pc + 4 + 696)).advancePC

def installClear (s : State) : State :=
  ((installCallback s).setMem ((installCallback s).mem.write64 (s.sp + 264) 0)).advancePC

def installArg (s : State) : State :=
  ((installClear s).writeReg64 (.gpr 10) (s.sp + 208)).advancePC

def installPair (s : State) : State :=
  (Discv5.Bucket.ARM64.savePair (installArg s) (s.sp + 232) (.gpr 9) (.gpr 10)).advancePC

def installOld (s : State) : State :=
  ((installPair s).writeReg64 (.gpr 9)
    ((installPair s).mem.read64 (s.readReg64 .x0 + 8))).advancePC

def installSaveOld (s : State) : State :=
  ((installOld s).setMem ((installOld s).mem.write64 (s.sp + 248)
    ((installOld s).readReg64 (.gpr 9)))).advancePC

def installHead (s : State) : State :=
  ((installSaveOld s).writeReg64 (.gpr 9) (s.sp + 232)).advancePC

def installWriteHead (s : State) : State :=
  ((installHead s).setMem ((installHead s).mem.write64 (s.readReg64 .x0 + 8) (s.sp + 232))).advancePC

def installComplete (s : State) : State :=
  let t := installWriteHead s
  let u := (t.writeReg32 .x0 (t.mem.read32 (s.sp + 224))).advancePC
  (u.writeReg64 .x1 0).advancePC

set_option maxHeartbeats 3000000 in
theorem install_execution (base : Address) (s : State)
    (aligned : s.spAligned = true)
    (threadSlot : s.mem.canWrite (s.sp + 256) 8 = true)
    (clearSlot : (installCallback s).mem.canWrite (s.sp + 264) 8 = true)
    (callbackSlot : (installArg s).mem.canWrite (s.sp + 232) 8 = true)
    (argumentSlot : (installArg s).mem.canWrite (s.sp + 232 + 8) 8 = true)
    (readHead : (installPair s).mem.canRead (s.readReg64 .x0 + 8) 8 = true)
    (savedSlot : (installOld s).mem.canWrite (s.sp + 248) 8 = true)
    (writeHead : (installHead s).mem.canWrite (s.readReg64 .x0 + 8) 8 = true)
    (oldState : (installWriteHead s).mem.canRead (s.sp + 224) 4 = true) :
    installInstructions.foldl (fun t i => (linkedProgram base).evalInst i t) s =
      installComplete s := by
  have a : (linkedProgram base).evalInst (.str .X64 .x0 (.Offset .sp 256)) s =
      installThread s := localStore base s .X64 .x0 256 aligned threadSlot
  have b : (linkedProgram base).evalInst (.adr false (.gpr 9) 696) (installThread s) =
      installCallback s := rfl
  have c : (linkedProgram base).evalInst (.str .X64 .xzr (.Offset .sp 264)) (installCallback s) =
      installClear s := localStore base (installCallback s) .X64 .xzr 264 aligned clearSlot
  have d : (linkedProgram base).evalInst (.addSubImm .W64 .ADD (.gpr 10) .sp 208 false) (installClear s) =
      installArg s := addImmediate base _ _ _ _
  have e : (linkedProgram base).evalInst (.stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 232)) (installArg s) =
      installPair s := storePair base (installArg s) 232 (.gpr 9) (.gpr 10) aligned callbackSlot argumentSlot
  have f : (linkedProgram base).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset .x0 8)) (installPair s) =
      installOld s := by
    change (if !((installPair s).mem.canRead ((installPair s).readReg64 .x0 + 8) 8) then _ else _) = _
    rw [show (installPair s).readReg64 .x0 = s.readReg64 .x0 from rfl, readHead]
    rfl
  have g : (linkedProgram base).evalInst (.str .X64 (.gpr 9) (.Offset .sp 248)) (installOld s) =
      installSaveOld s := localStore base (installOld s) .X64 (.gpr 9) 248 aligned savedSlot
  have h : (linkedProgram base).evalInst (.addSubImm .W64 .ADD (.gpr 9) .sp 232 false) (installSaveOld s) =
      installHead s := addImmediate base _ _ _ _
  have j : (linkedProgram base).evalInst (.str .X64 (.gpr 9) (.Offset .x0 8)) (installHead s) =
      installWriteHead s := threadStore64 base (installHead s) 9 0 8 writeHead
  have k : (linkedProgram base).evalInst (.ldr .W32 .W32 false .x0 (.Offset .sp 224)) (installWriteHead s) =
      ((installWriteHead s).writeReg32 .x0 ((installWriteHead s).mem.read32 (s.sp + 224))).advancePC :=
    by
      rw [show (linkedProgram base).evalInst (.ldr .W32 .W32 false .x0 (.Offset .sp 224))
        (installWriteHead s) = _ from localLoad32 base (installWriteHead s) .x0 224 aligned oldState]
      simp [State.writeReg, State.writeReg32, BitVec.truncate, BitVec.zeroExtend,
        BitVec.setWidth_setWidth_of_le]
      rfl
  simp only [installInstructions, List.foldl_cons, List.foldl_nil, a, b, c, d, e, f, g, h, j, k]
  rfl

end Discv5.ShellReceive.MacOS.ARM64
