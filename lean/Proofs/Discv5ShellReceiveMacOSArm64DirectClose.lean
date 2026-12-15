import Proofs.Discv5ShellReceiveMacOSArm64CallbackRead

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

structure CloseResult where
  value : Address
  errno : BitVec 32

def CloseResult.reply (r : CloseResult) (c : Timer.Context) (s : State) : ServiceReturn :=
  ⟨r.value,s.mem.write32 c.process.errnoAddress r.errno⟩

def closeArg (s : State) :=
  (s.writeReg32 .x0 ((s.readReg64 (.gpr 10)).truncate 32)).advancePC

theorem close_move (base : Address) (s : State) :
    (linkedProgram base).evalInst callbackCloseArg s = closeArg s := by
  simp [callbackCloseArg,closeArg,Program.evalInst,execInstWithSvc,evalLogical,
    shiftVal,shift32,State.readReg64,State.writeReg,State.writeReg32,State.readReg,State.readReg32,
    BitVec.zeroExtend,BitVec.truncate,BitVec.setWidth_setWidth_of_le]

structure Restored (s t : State) : Prop where
  saved : Saved s t
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  live : t.status = .Running

theorem Restored.before (r : Restored t u) (f : Stable s t) : Restored s u :=
  ⟨f.saved.trans r.saved,r.pc.trans f.link,r.stack.trans f.stack,r.live⟩

def FinishRun (c : Timer.Context) (s : State) (fd : UInt32) (abi : ABICompletion)
    (r : CloseResult) (tr : List Observation) (t : State) :=
  ∃ stub, tr = [observe callbackCloseArg s,observe (invocationInstruction closeImage) (closeArg s)] ++ stub ∧
    Segment c.base c.stop s [observe callbackCloseArg s] (closeArg s) ∧
    CloseRun c (closeArg s) fd abi (r.reply c (closeArg s)) stub t

theorem finish (e : Entry c s) (pc : s.pc = sitePC c.base 230) (fd : BitVec 32)
    (value : s.readReg64 (.gpr 10) = fd.zeroExtend 64)
    (abi : ABICompletion) (r : CloseResult) :
    ∃ tr t, FinishRun c s (UInt32.ofBitVec fd) abi r tr t ∧ tr.length = 5 ∧
      Restored s t ∧ t.mem = s.mem.write32 c.process.errnoAddress r.errno := by
  have step := e.step pc callbackCloseArg (by decide) (by decide +kernel)
  rw [close_move] at step
  have f : Stable s (closeArg s) :=
    Stable.reg s 0 (((s.readReg64 (.gpr 10)).truncate 32).zeroExtend 64) (by decide)
  have next : (closeArg s).pc = sitePC c.base 231 := Timer.advance pc
  have args := (callback_close_arg c.base s).2.2.2
  rw [close_move,value] at args
  have reduce : (fd.zeroExtend 64).truncate 32 = fd := by
    simp [BitVec.zeroExtend,BitVec.truncate,BitVec.setWidth_setWidth_of_le]
  rw [reduce] at args
  obtain ⟨stub,t,n,run,save,site,sp,active,mem,_⟩ :=
    tail_close (e.advance f) next _ args abi (r.reply c (closeArg s))
  exact ⟨_,t,⟨stub,rfl,step,run⟩,by simp [n],
    (Restored.mk save site sp active).before f,mem⟩

def DirectRun (c : Timer.Context) (s : State) (abi : ABICompletion) (r : CloseResult)
    (trace : List Observation) (t : State) :=
  ∃ front v tail, trace = front ++ tail ∧ Segment c.base c.stop s front v ∧
    FinishRun c v (UInt32.ofBitVec (descriptor s)) abi r tail t

theorem direct (e : Entry c s) (pc : s.pc = sitePC c.base 223)
    (bitmap : s.mem.canRead (s.readReg64 .x0 + 56) 8 = true)
    (queue : s.mem.canRead (s.readReg64 .x0) 4 = true)
    (empty : bitmapWord s = 0) (abi : ABICompletion) (r : CloseResult) :
    ∃ trace t, DirectRun c s abi r trace t ∧ trace.length = 8 ∧
      Restored s t ∧ t.mem = s.mem.write32 c.process.errnoAddress r.errno := by
  obtain ⟨front,v,n,run,f,site,_,fd⟩ := dispatch e pc bitmap queue
  rw [callbackDest,if_pos empty] at site
  obtain ⟨tail,t,path,m,restored,mem⟩ := finish (e.advance f) site _ fd abi r
  rw [f.memory] at mem
  exact ⟨_,t,⟨front,v,tail,rfl,run,path⟩,by simp [n,m],restored.before f,mem⟩

end Cleanup

end Discv5.ShellReceive.MacOS.ARM64
