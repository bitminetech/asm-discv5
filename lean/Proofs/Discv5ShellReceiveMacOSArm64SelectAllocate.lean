import Proofs.Discv5ShellReceiveMacOSArm64SelectEnter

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

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult readyDescriptorCount)
variable {origin due : Nat}

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
open Discv5.ENREndpoint.ARM64 (canRead_slice)
open Now (savedBase ReturnedFrame)
variable {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {old : CancelState} {abi : TimerABI}
    {r : QueueOutput} {q : Queue} {req : ReceiveRequest}

def allocTest : Instr := .cbz .W64 false .x0 128

theorem alloc_test (h : Active c s) (pc : s.pc = sitePC c.base 108) :
    let slot := if s.readReg64 .x0 = 0 then 140 else 109
    Segment c.base c.stop s [observe allocTest s] (s.setPC (sitePC c.base slot)) := by
  have step := h.step pc allocTest (by decide) (by decide +kernel)
  have target : (linkedProgram c.base).evalInst allocTest s =
      s.setPC (sitePC c.base (if s.readReg64 .x0 = 0 then 140 else 109)) := by
    simp only [allocTest,Program.evalInst,execInstWithSvc,State.readReg]
    by_cases zero : s.readReg64 .x0 = 0#64 <;>
      simp [zero,State.setPC,State.advancePC,pc,sitePC,BitVec.add_assoc]
  rw [target] at step
  exact step

structure SetABI where
  guard : ABICompletion
  allocate : ABICompletion

def AllocateRun (c : Context) (s : State) (old : CancelState) (abi : SetABI)
    (r : ServiceReturn) (trace : List Observation) (t : State) :=
  ∃ front u stub v, trace = front ++ [observe (invocationInstruction Service.allocate.image) u] ++
    stub ++ [observe allocTest v] ∧ SelectEnter c s old abi.guard front u ∧
    Invocation c Service.allocate u (.common (.allocate (BitVec.ofNat 64 (countWords c s)) 4))
      abi.allocate r stub v ∧ Segment c.base c.stop v [observe allocTest v] t

theorem allocate (h : Active c s) (pc : s.pc = sitePC c.base 97)
    (first : s.mem.canRead (c.sp+200) 4 = true) (second : s.mem.canRead (c.sp+208) 4 = true)
    (old : CancelState) (abi : SetABI) (r : ServiceReturn)
    (loans : ErrorLoans c.base c.stop c.exports c.process c.sp c.event r.memory) :
    ∃ trace t, AllocateRun c s old abi r trace t ∧ trace.length = 18 ∧ Active c t ∧
      t.pc = sitePC c.base (if r.value = 0 then 140 else 109) ∧ Kept s t ∧ t.mem = r.memory ∧
      t.readReg64 .x0 = r.value ∧ t.readReg32 (.gpr 24) = highFD (socketFD c s) (queueFD c s) ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧ t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
  obtain ⟨front,u,path,n,a,site,f,high,ready,err,args⟩ := select_enter h pc first second old abi.guard
  obtain ⟨stub,v,m,call,post⟩ := invoke Service.allocate a site _ args abi.allocate r
  have act := a.post post loans
  have test := alloc_test act post.pc
  rw [post.value] at test
  let t := v.setPC (sitePC c.base (if r.value = 0 then 140 else 109))
  have g : Frame v t := ⟨rfl,Kept.of_regs rfl,rfl⟩
  have tick : v.readReg64 (.gpr 24) = u.readReg64 (.gpr 24) := post.kept 24 (by decide) (by decide)
  refine ⟨_,t,⟨front,u,stub,v,rfl,path,call,test⟩,by simp [m,n],act.keep g act.live,rfl,
    (f.args.trans post.args).trans g.args,post.memory,post.value,?_,post.ready.trans ready,post.error.trans err⟩
  change (v.readReg64 (.gpr 24)).truncate 32 = _
  rw [tick]; exact high

end Timer

end Discv5.ShellReceive.MacOS.ARM64
