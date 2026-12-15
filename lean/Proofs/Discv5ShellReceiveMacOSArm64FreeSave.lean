import Proofs.Discv5ShellReceiveMacOSArm64FreeFrame

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOS.Imports (armImages Image)

namespace Cleanup

variable {c : Timer.Context} {s t u : State}

open Timer (Access Area Invocation)
open Discv5.Bucket.ARM64 (read64_write64)

theorem push_pair (e : Entry c s) (pc : s.pc = sitePC c.base 226)
    (a : Access c s.mem) (align : s.spAligned = true) (scratch : Scratch c s.mem s.sp) :
    let v := savedCallback s
    Segment c.base c.stop s [observe callbackSave s] v ∧ Entry c v ∧
      v.pc = sitePC c.base 227 ∧ Access c v.mem ∧ Saved s v := by
  have fdSlot : s.mem.canWrite (s.sp - 16#64) 8 = true := by
    have grant := Discv5.Action.ARM64.slice_write _ _ _ 0 8 scratch.write (by decide)
    simpa using grant
  have returnSlot : s.mem.canWrite (s.sp - 16#64 + 8) 8 = true :=
    Discv5.Action.ARM64.slice_write _ _ _ 8 8 scratch.write (by decide)
  have first := e.step pc callbackSave (by decide) (by decide +kernel)
  have effect : (linkedProgram c.base).evalInst callbackSave s = savedCallback s := by
    change (if !s.spAligned then _ else _) = _
    rw [align]
    change (if !(s.mem.canWrite (s.sp + (-16#64)) 8 &&
        s.mem.canWrite (s.sp + (-16#64) + 8) 8) then _ else _) = _
    rw [← BitVec.sub_eq_add_neg,fdSlot,returnSlot]
    simp only [Bool.and_self,Bool.not_true,Bool.false_eq_true,if_false]
    change ((Discv5.Bucket.ARM64.savePair s (s.sp + (-16#64)) (.gpr 10) .lr).writeReg64
      .sp (s.sp + (-16#64))).advancePC = _
    rw [← BitVec.sub_eq_add_neg];rfl
  rw [effect] at first
  have b : Access c (savedCallback s).mem := spill_access a scratch (s.readReg64 (.gpr 10)) (s.readReg64 .lr)
  exact ⟨first,from_access b e e.live,Timer.advance pc,b,Saved.same rfl⟩

def freeArgs (s : State) := ((savedCallback s).writeReg64 .x0 (s.readReg64 (.gpr 9))).advancePC

theorem free_args (e : Entry c s) (pc : s.pc = sitePC c.base 226)
    (a : Access c s.mem) (align : s.spAligned = true) (scratch : Scratch c s.mem s.sp) :
    let t := freeArgs s
    ∃ tr, tr.length = 2 ∧ Segment c.base c.stop s tr t ∧ Entry c t ∧
      t.pc = sitePC c.base 228 ∧ Access c t.mem ∧ Saved s t ∧
      t.mem = spills s.mem s.sp (s.readReg64 (.gpr 10)) (s.readReg64 .lr) ∧
      request (.common .releaseSet) t = .common (.release (s.readReg64 (.gpr 9))) := by
  obtain ⟨first,h,site,acc,saved⟩ := push_pair e pc a align scratch
  have second := h.step site callbackFreeArg (by decide) (by decide +kernel)
  have move : (linkedProgram c.base).evalInst callbackFreeArg (savedCallback s) = freeArgs s :=
    Discv5.Action.ARM64.move_gpr c.base (savedCallback s) .x0 (.gpr 9)
  rw [move] at second
  have f : Stable (savedCallback s) (freeArgs s) :=
    Stable.reg (savedCallback s) 0 (s.readReg64 (.gpr 9)) (by decide)
  exact ⟨_,rfl,first.append second,h.advance f,Timer.advance site,acc,saved.trans f.saved,rfl,rfl⟩

def restoredPair (s : State) :=
  (Discv5.Bucket.ARM64.loadPair (s.writeReg64 .sp (s.sp + 16)) s.sp (.gpr 10) .lr).advancePC

theorem pop_pair (e : Entry c s) (pc : s.pc = sitePC c.base 229)
    (aligned : s.spAligned = true) (fdSlot : s.mem.canRead s.sp 8 = true)
    (returnSlot : s.mem.canRead (s.sp+8) 8 = true) :
    let t := restoredPair s
    Segment c.base c.stop s [observe callbackRestore s] t ∧ Entry c t ∧
      t.pc = sitePC c.base 230 ∧ Saved s t ∧ t.sp = s.sp+16 ∧ t.mem = s.mem ∧
      t.readReg64 .lr = s.mem.read64 (s.sp+8) ∧ t.readReg64 (.gpr 10) = s.mem.read64 s.sp := by
  have step := e.step pc callbackRestore (by decide) (by decide +kernel)
  have effect : (linkedProgram c.base).evalInst callbackRestore s = restoredPair s := by
    change (if !s.spAligned then _ else _) = _
    rw [aligned]
    change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8) 8) then _ else _) = _
    rw [fdSlot,returnSlot];rfl
  rw [effect] at step
  refine ⟨step,⟨e.image,e.imports,e.slide,e.outside,e.live⟩,Timer.advance pc,?_,rfl,rfl,rfl,rfl⟩
  intro i hi other
  have small : i ≠ 10#5 := by intro eq;rw [eq] at hi;contradiction
  change i ≠ 30#5 at other
  simp [restoredPair,Discv5.Bucket.ARM64.loadPair,State.writeReg64,State.advancePC,
    RegFile.write,RegFile.read,small,other]

end Cleanup

end Discv5.ShellReceive.MacOS.ARM64
