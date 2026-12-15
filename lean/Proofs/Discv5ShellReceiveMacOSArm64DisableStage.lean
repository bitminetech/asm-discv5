import Proofs.Discv5ShellReceiveMacOSArm64Silent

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

def disableCheck (c : Context) (old : CancelState) (abi : ABICompletion) : Contract :=
  expects (.common .cancellationState) (.common (.cancelState 0 (c.sp+224)))
    c.sp (sitePC c.base 44) abi (fun dest reply =>
      reply = setCancelReturn c.process dest.mem (c.sp+224) (cancelWord old))

theorem DisableRun.stage {old : CancelState}
    (run : DisableRun c s old abi tr t) (h : Active c s) (start : s.pc = sitePC c.base 41)
    (current : LoadedAt c s l) (area : LoadArea watch c) :
    Stage watch c s t l (l.advance c Service.disableAcquire.image) 14 [disableCheck c old abi] := by
  obtain ⟨_,_,_,_,call⟩ := run
  obtain ⟨front,n,path,active,_,frame,_⟩ := disable_setup h start
  have lead := Stage.silent path current area frame.memory n (disable_silent h start path n)
  have save := Invocation.cancel_visit (old := old) (mode := 0) (ptr := c.sp+224)
    call active lead.loaded area (.inr rfl)
  exact lead.append save.stage

def queueCheck (c : Context) (out : QueueOutput) (abi : ABICompletion) : Contract :=
  expects (.common .openQueue) (.common .queue) c.sp (sitePC c.base 45) abi
    (fun dest reply => reply = out.reply c dest)

theorem QueueRun.stage {out : QueueOutput}
    (a : Area c) (run : QueueRun c s out abi tr t) (h : Active c s) (current : LoadedAt c s l)
    (area : LoadArea watch c) :
    Stage watch c s t l (l.advance c Service.openQueue.image) 13 [queueCheck c out abi] := by
  obtain ⟨_,v,_,call,sign⟩ := run
  have enter := (call.open_visit h current area).stage
  obtain ⟨_,_,_,post⟩ := h.invoke call.start Service.openQueue abi (out.reply c s)
  have same : t = v.setPC (sitePC c.base (queueDest out)) := by
    have pos : Service.Post c.base 44 s v (out.reply c s) := call.finish.symm ▸ post
    have actual := queue_test (h.post pos (h.loans.word a.errno _)) pos.pc out pos.value
    exact (Retired.same_length (step := LinkedStep c.base c.stop) linked_unique sign.block actual.block rfl).2
  subst t
  exact enter.append (Stage.silent sign enter.loaded area rfl rfl
    (by intro o m;rw [List.mem_singleton.mp m];exact ⟨rfl,rfl⟩))

end Timer

end Discv5.ShellReceive.MacOS.ARM64
