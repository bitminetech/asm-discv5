import Proofs.Discv5ShellReceiveMacOSArm64TimerFrame
import Proofs.Discv5ShellReceiveMacOSQueue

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

def cancelWord : CancelState → UInt32
  | .disabled => 0
  | .enabled => 1

structure Area (c : Context) : Prop where
  handler : c.sp + 224 ≠ 0
  frame : WritableSpan c.base c.sp 272
  errno : WritableSpan c.base c.process.errnoAddress 4
  tls : ∀ i < 272, Apart (c.sp + BitVec.ofNat 64 i) c.process.errnoAddress 4

def saveMode (c : Context) (s : State) (old : CancelState) :=
  setCancelReturn c.process s.mem (c.sp + 224) (cancelWord old)

structure Invocation {slot : Nat} {op : NativeService} (c : Context) (site : Service.Site slot op)
    (s : State) (arg : Request) (abi : ABICompletion) (r : ServiceReturn)
    (tr : List Observation) (u : State) : Prop where
  start : s.pc = sitePC c.base slot
  run : Service.Call site c.base c.stop c.exports s tr
  args : request op (Service.platform site c.base c.exports s) = arg
  finish : u = next c site s abi r

theorem invoke {slot : Nat} {op : NativeService} (i : Service.Site slot op) (h : Active c s)
    (pc : s.pc = sitePC c.base slot) (arg : Request) (arguments : request op s = arg)
    (abi : ABICompletion) (reply : ServiceReturn) :
    ∃ tr u, tr.length = 3 ∧ Invocation c i s arg abi reply tr u ∧ Service.Post c.base slot s u reply := by
  obtain ⟨tr,n,call,p⟩ := h.invoke pc i abi reply
  exact ⟨tr,_,n,⟨pc,call,call.args.trans arguments,rfl⟩,p⟩

def disableArgs (s : State) :=
  (((s.writeReg32 .x0 0).advancePC).writeReg64 .x1 (s.sp + 224)).advancePC

theorem disable_setup (h : Active c s) (pc : s.pc = sitePC c.base 41) :
    let v := disableArgs s
    ∃ tr, tr.length = 2 ∧ Segment c.base c.stop s tr v ∧ Active c v ∧
      v.pc = sitePC c.base 43 ∧ Frame s v ∧
      request (.common .cancellationState) v = .common (.cancelState 0 (c.sp + 224)) ∧
      v.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) := by
  let w := (s.writeReg32 .x0 0).advancePC
  have k : Active c w := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have first := h.step pc (.moveWide .W32 .MOVZ .x0 0 0) (by decide) (by decide +kernel)
  have p : w.pc = sitePC c.base 42 := by
    change s.pc + 4#64 = _
    rw [pc]; simp [sitePC,BitVec.add_assoc]
  have second := k.step p (.addSubImm .W64 .ADD .x1 .sp 224 false) (by decide) (by decide +kernel)
  have effect : (linkedProgram c.base).evalInst (.addSubImm .W64 .ADD .x1 .sp 224 false) w =
      disableArgs s := addImmediate c.base w .x1 .sp 224
  rw [effect] at second
  have frame : Frame s (disableArgs s) := ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  refine ⟨_,rfl,first.append second,h.keep frame h.live,?_,frame,?_,rfl⟩
  · change w.pc + 4#64 = _
    rw [p]; simp [sitePC,BitVec.add_assoc]
  · rw [← h.stack]; rfl

def DisableRun (c : Context) (s : State) (old : CancelState) (abi : ABICompletion)
    (trace : List Observation) (t : State) :=
  ∃ a b, trace = a ++ [observe (invocationInstruction Service.disableAcquire.image) (disableArgs s)] ++ b ∧
    Segment c.base c.stop s a (disableArgs s) ∧
    Invocation c Service.disableAcquire (disableArgs s) (.common (.cancelState 0 (c.sp + 224)))
      abi (saveMode c s old) b t

theorem disable (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 41)
    (old : CancelState) (abi : ABICompletion) :
    ∃ trace t, DisableRun c s old abi trace t ∧ trace.length = 6 ∧ Active c t ∧
      t.pc = sitePC c.base 44 ∧ Kept s t ∧ t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) ∧
      t.mem = s.mem.write32 (c.sp + 224) (cancelWord old).toBitVec := by
  obtain ⟨front,n,path,active,site,frame,args,tick⟩ := disable_setup h pc
  obtain ⟨stub,t,m,call,post⟩ :=
    invoke Service.disableAcquire active site _ args abi (saveMode c s old)
  have memory : (saveMode c s old).memory = s.mem.write32 (c.sp + 224) (cancelWord old).toBitVec := by
    unfold saveMode setCancelReturn
    rw [if_neg a.handler]; rfl
  refine ⟨_,t,⟨front,stub,rfl,path,call⟩,?_,active.post post ?_,post.pc,
    frame.args.trans post.args,post.tick.trans tick,post.memory.trans memory⟩
  · simp [n,m]
  · rw [memory]
    exact h.loans.word (a.frame.subspan 224 4 (by decide)) _

end Timer

end Discv5.ShellReceive.MacOS.ARM64
