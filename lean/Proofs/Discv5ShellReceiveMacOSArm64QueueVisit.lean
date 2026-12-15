import Proofs.Discv5ShellReceiveMacOSArm64CancelVisit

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

theorem Invocation.errno_visit {value : Address} {err : UInt32}
    (h : Invocation c site s arg abi ⟨value,s.mem.write32 c.process.errnoAddress err.toBitVec⟩ tr t)
    (active : Active c s) (current : LoadedAt c s l) (area : LoadArea watch c) :
    Visit watch c site s arg abi ⟨value,s.mem.write32 c.process.errnoAddress err.toBitVec⟩ t l
      (fun dest reply => reply = ⟨value,dest.mem.write32 c.process.errnoAddress err.toBitVec⟩) := by
  apply h.visit active current area
  · refine (Changes.refl _ _).word _ ?_
    exact fun j hj => .inr ⟨j,hj,rfl⟩
  intro writes supported dest mem
  rw [mem,Binding.overlay_dword _ _ _ _ (fun w m => (area.data _ (.inl (supported w m))).2)]
  rfl

theorem Invocation.open_visit {out : QueueOutput}
    (h : Invocation c Service.openQueue s (.common .queue) abi (out.reply c s) tr t)
    (active : Active c s) (current : LoadedAt c s l) (area : LoadArea watch c) :
    Visit watch c Service.openQueue s (.common .queue) abi (out.reply c s) t l
      (fun dest reply => reply = out.reply c dest) :=
  Invocation.errno_visit (value := out.value) (err := out.errno) h active current area

theorem Invocation.thread_visit
    (h : Invocation c Service.thread s (.common .self) abi (threadReply c s) tr t)
    (active : Active c s) (current : LoadedAt c s l) (area : LoadArea watch c) :
    Visit watch c Service.thread s (.common .self) abi (threadReply c s) t l
      (fun dest reply => reply.value = c.process.thread ∧ reply.memory = dest.mem) :=
  h.fixed_visit active current area

theorem Invocation.lookup_visit {lookup : ErrnoSite n}
    (h : Invocation c lookup s (.common .errno) abi (errnoPointer c s) tr t)
    (active : Active c s) (current : LoadedAt c s l) (area : LoadArea watch c) :
    Visit watch c lookup s (.common .errno) abi (errnoPointer c s) t l
      (fun dest reply => reply.value = c.process.errnoAddress ∧ reply.memory = dest.mem) :=
  h.fixed_visit active current area

end Timer

end Discv5.ShellReceive.MacOS.ARM64
