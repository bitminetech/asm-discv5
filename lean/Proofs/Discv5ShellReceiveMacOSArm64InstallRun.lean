import Proofs.Discv5ShellReceiveMacOSArm64InstallMemory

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

variable {old : CancelState}

def linkedMemory (c : Context) (m : Memory) :=
  linkMemory c.sp c.process.thread (LocalCall.target c.base .cleanup) m

structure Installed (c : Context) (s t : State) (old : CancelState) : Prop where
  active : Active c t
  pc : t.pc = sitePC c.base 59
  args : Kept s t
  tick : t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24)
  memory : t.mem = linkedMemory c s.mem
  writable : t.mem.canWrite c.sp 272 = true
  call : request (.common .cancellationState) t = .common (.cancelState (cancelWord old) 0)

theorem installed_args (h : Active c s) (pthread : Thread c s) (saved : SavedMode c s old)
    (thread : s.readReg64 .x0 = c.process.thread) (pc : s.pc = sitePC c.base 48) :
    request (.common .cancellationState) (installComplete s) =
      .common (.cancelState (cancelWord old) 0) := by
  have free : ThreadApart c.sp (c.process.thread+8) := by rw [← thread]; exact pthread.apart
  have mem := install_memory h pc pthread thread
  rw [install_final] at mem
  have read : (installWriteHead s).mem.read32 (s.sp+224) = (cancelWord old).toBitVec := by
    rw [mem,h.stack]
    exact (link_word free _ _ 224 (by decide)).trans saved.value
  unfold installComplete
  dsimp only
  rw [read]
  cases old <;> rfl

set_option maxHeartbeats 600000 in
theorem install_run (h : Active c s) (a : Area c) (pc : s.pc = sitePC c.base 48)
    (pthread : Thread c s) (thread : s.readReg64 .x0 = c.process.thread)
    (saved : SavedMode c s old) (writable : s.mem.canWrite c.sp 272 = true) :
    ∃ tr, tr.length = 11 ∧ Segment c.base c.stop s tr (installComplete s) ∧
      Installed c s (installComplete s) old := by
  have space := install_space h a pthread writable saved.grant
  obtain ⟨tr,len,run,dest,live⟩ := (install_block h space pc).run h.loans.idle.outside 11 (by decide)
  have ready : Access c (installComplete s).mem := by rw [install_final]; exact space.headOK
  have args : Kept s (installComplete s) := ⟨rfl,rfl,rfl⟩
  exact ⟨tr,len,run,h.replace rfl args live ready.loans,dest,args,rfl,
    install_memory h pc pthread thread,ready.frame,installed_args h pthread saved thread pc⟩

def EnableRun (c : Context) (s : State) (old : CancelState) (abi : ABICompletion)
    (trace : List Observation) (t : State) :=
  ∃ path stub, trace = path ++ [observe (invocationInstruction Service.enableTimer.image)
    (installComplete s)] ++ stub ∧ Segment c.base c.stop s path (installComplete s) ∧
    Invocation c Service.enableTimer (installComplete s) (.common (.cancelState (cancelWord old) 0))
      abi (restoreReply c (installComplete s)) stub t

theorem enable (h : Active c s) (a : Area c) (pc : s.pc = sitePC c.base 48)
    (pthread : Thread c s) (thread : s.readReg64 .x0 = c.process.thread)
    (saved : SavedMode c s old) (writable : s.mem.canWrite c.sp 272 = true) (abi : ABICompletion) :
    ∃ trace t, EnableRun c s old abi trace t ∧ trace.length = 15 ∧ Active c t ∧
      t.pc = sitePC c.base 60 ∧ Kept s t ∧ t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) ∧
      t.mem = linkedMemory c s.mem ∧ t.mem.canWrite c.sp 272 = true := by
  obtain ⟨front,n,path,data⟩ := install_run h a pc pthread thread saved writable
  obtain ⟨stub,t,m,call,post⟩ := invoke Service.enableTimer data.active data.pc _ data.call abi
    (restoreReply c (installComplete s))
  obtain ⟨active,f⟩ := data.active.unchanged post rfl
  refine ⟨_,t,⟨front,stub,rfl,path,call⟩,?_,active,post.pc,data.args.trans post.args,
    post.tick.trans data.tick,f.memory.trans data.memory,?_⟩
  · simp [n,m]
  · rw [f.memory]; exact data.writable

end Timer

end Discv5.ShellReceive.MacOS.ARM64
