import Proofs.Discv5ShellReceiveMacOSArm64SinglePollStage
import Proofs.Discv5ShellReceiveMacOSArm64DatagramPath

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}


open Discv5.ShellReceive.MacOSWait (WaitPlan)
variable {mode : WaitPlan}

open Discv5.ShellReceive (Event received)
variable {req : ReceiveRequest}

theorem single_timeout (h : Active c s) (pc : s.pc = sitePC c.base 178)
    (safe : EventApart s) (current : LoadedAt c s l) (area : LoadArea watch c) (idle : IdleArea watch c) :
    ∃ out, Stage watch c s out l l 13 [] ∧ Reloaded s out ∧ EventImage out.mem c.event (.idle 0) := by
  let ins := Instr.moveWide .W64 .MOVZ (.gpr 9) 0 0
  let u := (linkedProgram c.base).evalInst ins s
  let v := (linkedProgram c.base).evalInst (.b 132) u
  have first := h.step pc ins (by decide) (by decide +kernel)
  have a : Active c u := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have pos : u.pc = sitePC c.base 179 := advance pc
  have second := a.step pos (.b 132) (by decide) (by decide +kernel)
  have b : Active c v := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have start : Stage watch c s v l l 2 [] := by
    apply Stage.silent (first.append second) current area rfl rfl
    intro o m
    simp only [List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> exact ⟨rfl,rfl⟩
  have target : v.pc = sitePC c.base 212 := by
    change u.pc + 132#64 = _
    rw [pos]
    simp [sitePC,BitVec.add_assoc,BitVec.reduceAdd]
  have last := idle_return_stage b target start.loaded area idle
  have loans : IdleLoans c.base c.stop v.mem v.sp (v.readReg64 (.gpr 21)) := by
    rw [b.stack,b.event];exact b.loans.idle
  obtain ⟨_,mem,_⟩ := idle_return_exact (s := v) loans.image b.live target
    (fun i => loans.outside (idleSlot i)) (fun i => loans.outside (returnSlot i))
    loans.separate loans.writable b.aligned loans.saved
  have writes : (idleWritten v).mem = idleBytes s.mem (s.readReg64 (.gpr 21)) 0 := mem
  refine ⟨_,start.append last,idle_reloaded h.live rfl safe writes,?_⟩
  rw [mem,b.event]
  exact idle_image _ _ 0

theorem single_error (h : Active c s) (pc : s.pc = sitePC c.base 209)
    (safe : EventApart s) (current : LoadedAt c s l) (area : LoadArea watch c) (idle : IdleArea watch c)
    (lookup : ABICompletion) (errno : UInt32) (error : s.mem.read32 c.process.errnoAddress = errno.toBitVec) :
    ∃ out, Stage watch c s out l (l.advance c errnoImport) 25 [lookupCheck c 209 lookup] ∧
      Reloaded s out ∧ EventImage out.mem c.event (nativeIdle errno) := by
  have stage := error_to_return_stage h pc current area idle lookup
  have loans : IdleLoans c.base c.stop s.mem s.sp (s.readReg64 (.gpr 21)) := by
    rw [h.stack,h.event];exact h.loans.idle
  obtain ⟨_,_,_,_,_,_,_,_,writes,_,_⟩ := error_to_return (s := s) loans h.loans.imports
    h.slide pc h.live h.aligned lookup c.process h.loans.readable
  let u := resumedErrno c.base c.exports s lookup c.process
  have stored : (idleWritten (errorOutput u)).mem = idleBytes s.mem (s.readReg64 (.gpr 21))
      ((s.mem.read32 c.process.errnoAddress).zeroExtend 64) := writes
  refine ⟨_,stage,idle_reloaded (t := idleWritten (errorOutput u)) h.live rfl safe stored,?_⟩
  have code : errno.toBitVec.zeroExtend 64 = (UInt64.ofNat errno.toNat).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  rw [writes,error,code,h.event]
  exact idle_image _ _ _

end Timer

end Discv5.ShellReceive.MacOS.ARM64
