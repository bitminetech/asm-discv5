import Proofs.Discv5ShellReceiveMacOSArm64AcquireStage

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

def threadCheck (c : Context) (abi : ABICompletion) : Contract :=
  expects (.common .currentThread) (.common .self) c.sp (sitePC c.base 48) abi
    (fun dest reply => reply.value = c.process.thread ∧ reply.memory = dest.mem)

theorem ThreadRun.stage (run : ThreadRun c s abi tr t)
    (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 46)
    (writable : s.mem.canWrite c.sp 272 = true) (current : LoadedAt c s l) (area : LoadArea watch c) :
    Stage watch c s t l (l.advance c Service.thread.image) 13 [threadCheck c abi] := by
  obtain ⟨_,_,_,_,call⟩ := run
  have grant : Access c s.mem := ⟨h.loans,writable⟩
  have write : s.mem.canWrite (s.sp+208) 4 = true := by
    rw [h.stack]; exact grant.part 208 4 (by decide)
  let ins : Instr := .str .W32 .x0 (.Offset .sp 208)
  have step := h.step pc ins (by decide) (by decide +kernel)
  have effect : (linkedProgram c.base).evalInst ins s = saveQueue s :=
    localStore c.base s .W32 .x0 208 h.aligned write
  rw [effect] at step
  have space : WritableSpan c.base (s.sp+208) 4 := by
    rw [h.stack]; exact a.frame.subspan 208 4 (by decide)
  have saved : Access c (saveQueue s).mem := grant.word _ space
  have nextPC : (saveQueue s).pc = sitePC c.base 47 := advance pc
  have active : Active c (saveQueue s) := h.replace rfl ⟨rfl,rfl,rfl⟩ h.live saved.loans
  have frame : Changes (localWrite c) s.mem (saveQueue s).mem := by
    apply (Changes.refl _ _).word
    rw [h.stack]
    exact (local_stack c).part 208 4 (by decide)
  have lead := Stage.segment step current (current.frame area frame) area (by
    intro addr allowed o m
    rw [List.mem_singleton.mp m]
    refine ⟨by simp [ins,observe],?_⟩
    intro p n eq
    change some (s.sp+208,4) = some (p,n) at eq
    cases eq
    rw [h.stack]
    exact (area.data addr allowed).1.subspan 208 4 (by decide))
  exact lead.append (call.thread_visit active lead.loaded area).stage

end Timer

end Discv5.ShellReceive.MacOS.ARM64
