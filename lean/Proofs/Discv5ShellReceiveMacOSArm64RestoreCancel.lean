import Proofs.Discv5ShellReceiveMacOSArm64TimerErrno

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

structure SavedMode (c : Context) (s : State) (old : CancelState) : Prop where
  grant : s.mem.canRead (c.sp + 224) 4 = true
  value : s.mem.read32 (c.sp + 224) = (cancelWord old).toBitVec

theorem SavedMode.keep {old : CancelState} (h : SavedMode c s old) (f : Frame s t) :
    SavedMode c t old := by
  constructor <;> rw [f.memory]
  · exact h.grant
  · exact h.value

def loadMode (s : State) :=
  (s.writeReg .W32 .x0 ((s.mem.read32 (s.sp + 224)).zeroExtend 64)).advancePC

def restoreArgs (s : State) := ((loadMode s).writeReg64 .x1 0).advancePC

theorem restore_setup {old : CancelState} (h : Active c s) (saved : SavedMode c s old)
    (pc : s.pc = sitePC c.base 155) :
    let v := restoreArgs s
    ∃ tr, tr.length = 2 ∧ Segment c.base c.stop s tr v ∧ Active c v ∧
      v.pc = sitePC c.base 157 ∧ Frame s v ∧
      request (.common .cancellationState) v = .common (.cancelState (cancelWord old) 0) ∧
      v.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      v.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
  let ins : Instr := .ldr .W32 .W32 false .x0 (.Offset .sp 224)
  have first := h.step pc ins (by decide) (by decide +kernel)
  have effect : (linkedProgram c.base).evalInst ins s = loadMode s :=
    localLoad32 c.base s .x0 224 h.aligned (by rw [h.stack]; exact saved.grant)
  rw [effect] at first
  have a : Active c (loadMode s) := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have p : (loadMode s).pc = sitePC c.base 156 := advance pc
  have second := a.step p (.moveWide .W64 .MOVZ .x1 0 0) (by decide) (by decide +kernel)
  have frame : Frame s (restoreArgs s) := ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  refine ⟨_,rfl,first.append second,h.keep frame h.live,advance p,frame,?_,rfl,rfl⟩
  have value : s.mem.read32 (s.sp + 224) = (cancelWord old).toBitVec := by
    rw [h.stack]; exact saved.value
  unfold restoreArgs loadMode
  rw [value]
  cases old <;> rfl

def restoreReply (c : Context) (s : State) := setCancelReturn c.process s.mem 0 (cancelWord .disabled)

def RestoreRun (c : Context) (s : State) (old : CancelState) (abi : ABICompletion)
    (trace : List Observation) (t : State) :=
  ∃ a b, trace = a ++ [observe (invocationInstruction Service.restore.image) (restoreArgs s)] ++ b ∧
    Segment c.base c.stop s a (restoreArgs s) ∧
    Invocation c Service.restore (restoreArgs s) (.common (.cancelState (cancelWord old) 0))
      abi (restoreReply c s) b t

theorem restore {old : CancelState} (h : Active c s) (saved : SavedMode c s old)
    (pc : s.pc = sitePC c.base 155) (abi : ABICompletion) :
    ∃ trace t, RestoreRun c s old abi trace t ∧ trace.length = 6 ∧ Active c t ∧
      t.pc = sitePC c.base 158 ∧ Frame s t ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
  obtain ⟨front,n,path,active,site,frame,args,ready,err⟩ := restore_setup h saved pc
  obtain ⟨stub,t,m,call,post⟩ :=
    invoke Service.restore active site _ args abi (restoreReply c s)
  obtain ⟨out,f⟩ := active.unchanged post rfl
  refine ⟨_,t,⟨front,stub,rfl,path,call⟩,?_,out,post.pc,frame.trans f,
    post.ready.trans ready,post.error.trans err⟩
  simp [n,m]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
