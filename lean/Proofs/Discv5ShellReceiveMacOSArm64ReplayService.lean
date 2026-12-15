import Proofs.Discv5ShellReceiveMacOSArm64Replay
import Proofs.Discv5ShellReceiveMacOSArm64AmbientService

namespace Discv5.ShellReceive.MacOS.ARM64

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

theorem ImportedExec.recorded {i : Image (BitVec 32)}
    {base stop : Address} {exports : String → Address} {s t : State} {tr : List Observation}
    (run : ImportedExec base (base-Linked.base) i s tr t) (member : i ∈ armImages) :
    Recorded base stop exports s tr t := ⟨_,.finish (run.block member)⟩

theorem Service.Call.recorded {n : Nat} {op : NativeService} {i : Service.Site n op}
    {base stop : Address} {exports : String → Address} {s : State} {tr : List Observation}
    (h : Service.Call i base stop exports s tr) :
    Recorded base stop exports s ([observe (invocationInstruction i.image) s] ++ tr)
      (Service.platform i base exports s) :=
  h.transfer.recorded.append (h.stub.recorded i.member)

namespace Timer

variable {origin due : Nat}

theorem Invocation.recorded {n : Nat} {op : NativeService} {i : Service.Site n op}
    {c : Context} {s t : State} {arg : Request} {abi : ABICompletion} {r : ServiceReturn}
    {trace : List Observation} (h : Invocation c i s arg abi r trace t) :
    Recorded c.base c.stop c.exports s ([observe (invocationInstruction i.image) s] ++ trace) t := by
  rw [h.finish]
  exact h.run.recorded.reply op h.run.target abi r

theorem DisableRun.recorded {c : Context} {s : State} {old : CancelState} {abi : ABICompletion}
    {trace : List Observation} {t : State}
    (h : DisableRun c s old abi trace t) :
    Recorded c.base c.stop c.exports s trace t := by
  obtain ⟨_,_,rfl,a,b⟩ := h
  simpa only [List.append_assoc] using a.recorded.append b.recorded

theorem ThreadRun.recorded {c : Context} {s : State} {abi : ABICompletion} {tr : List Observation} {t : State}
    (h : ThreadRun c s abi tr t) :
    Recorded c.base c.stop c.exports s tr t := by
  obtain ⟨_,_,rfl,a,b⟩ := h
  simpa only [List.append_assoc] using a.recorded.append b.recorded

theorem QueueRun.recorded {c : Context} {s : State} {r : QueueOutput} {abi : ABICompletion}
    {trace : List Observation} {t : State}
    (h : QueueRun c s r abi trace t) :
    Recorded c.base c.stop c.exports s trace t := by
  obtain ⟨_,_,rfl,a,b⟩ := h
  simpa only [List.append_assoc] using a.recorded.append b.recorded

theorem AcquireRun.recorded {c : Context} {s : State} {old : CancelState} {abi : QueueABI}
    {r : QueueOutput} {tr : List Observation} {t : State}
    (h : AcquireRun c s old abi r tr t) :
    Recorded c.base c.stop c.exports s tr t := by
  obtain ⟨_,_,_,rfl,a,b⟩ := h
  simpa only [List.append_assoc] using a.recorded.append b.recorded

theorem RestoreRun.recorded {c : Context} {s : State} {old : CancelState} {abi : ABICompletion}
    {trace : List Observation} {t : State}
    (h : RestoreRun c s old abi trace t) :
    Recorded c.base c.stop c.exports s trace t := by
  obtain ⟨_,_,rfl,a,b⟩ := h
  simpa only [List.append_assoc] using a.recorded.append b.recorded

theorem GuardRun.recorded {slot : Nat} {i : GuardSite slot} {c : Context} {s : State} {old : CancelState}
    {abi : ABICompletion} {trace : List Observation} {t : State}
    (h : GuardRun i c s old abi trace t) :
    Recorded c.base c.stop c.exports s trace t := by
  obtain ⟨_,_,rfl,a,b⟩ := h
  simpa only [List.append_assoc] using a.recorded.append b.recorded

theorem EnableRun.recorded {c : Context} {s : State} {old : CancelState} {abi : ABICompletion}
    {trace : List Observation} {t : State}
    (h : EnableRun c s old abi trace t) :
    Recorded c.base c.stop c.exports s trace t := by
  obtain ⟨_,_,rfl,a,b⟩ := h
  simpa only [List.append_assoc] using a.recorded.append b.recorded

theorem RegisterRun.recorded {c : Context} {s : State} {r : Registration origin due} {result : RegisterOutput r}
    {abi : ABICompletion} {trace : List Observation} {t : State}
    (h : RegisterRun c s r result abi trace t) :
    Recorded c.base c.stop c.exports s trace t := by
  obtain ⟨_,_,_,_,_,rfl,a,_,b,d⟩ := h
  simpa only [List.append_assoc] using (a.recorded.append b.recorded).append d.recorded

theorem PairRun.recorded {c : Context} {s : State} {r : PairPollResult due origin} {out : PairOutput r}
    {abi : ABICompletion} {trace : List Observation} {t : State}
    (h : PairRun c s r out abi trace t) :
    Recorded c.base c.stop c.exports s trace t := by
  obtain ⟨_,_,_,_,_,rfl,a,_,b,d,_⟩ := h
  simpa only [List.append_assoc] using (a.recorded.append b.recorded).append d.recorded

theorem LookupRun.recorded {n : Nat} {c : Context} {i : ErrnoSite n} {s : State}
    {abi : ABICompletion} {trace : List Observation} {t : State}
    (h : LookupRun c i s abi trace t) :
    Recorded c.base c.stop c.exports s trace t := by
  obtain ⟨_,_,_,rfl,a,b⟩ := h
  simpa only [List.append_assoc] using a.recorded.append b.recorded

theorem NoQueueRun.recorded {c : Context} {s : State} {old : CancelState} {abi : FailureABI}
    {r : QueueOutput} {trace : List Observation} {out : State}
    (h : NoQueueRun c s old abi r trace out) :
    Recorded c.base c.stop c.exports s trace out := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl,a,b,d,e,f,g⟩ := h
  simpa only [List.append_assoc] using ((((a.recorded.append b.recorded).append d.recorded).append e.recorded).append f.recorded).append g.recorded

theorem SelectEnter.recorded {c : Context} {s : State} {old : CancelState} {guard : ABICompletion}
    {trace : List Observation} {t : State}
    (h : SelectEnter c s old guard trace t) :
    Recorded c.base c.stop c.exports s trace t := by
  obtain ⟨_,_,_,rfl,a,b⟩ := h
  simpa only [List.append_assoc] using a.recorded.append b.recorded

theorem AllocateRun.recorded {c : Context} {s : State} {old : CancelState} {abi : SetABI}
    {r : ServiceReturn} {trace : List Observation} {t : State}
    (h : AllocateRun c s old abi r trace t) :
    Recorded c.base c.stop c.exports s trace t := by
  obtain ⟨_,_,_,_,rfl,a,b,d⟩ := h
  simpa only [List.append_assoc] using (a.recorded.append b.recorded).append d.recorded

theorem SetRun.recorded {c : Context} {s : State} {old : CancelState} {abi : SetABI}
    {p : Address} {trace : List Observation} {t : State}
    (h : SetRun c s old abi p trace t) :
    Recorded c.base c.stop c.exports s trace t := by
  obtain ⟨_,_,_,rfl,a,b⟩ := h
  simpa only [List.append_assoc] using a.recorded.append b.recorded

theorem EnableSelectRun.recorded {c : Context} {s : State} {old : CancelState} {abi : ABICompletion}
    {trace : List Observation} {t : State}
    (h : EnableSelectRun c s old abi trace t) :
    Recorded c.base c.stop c.exports s trace t := by
  obtain ⟨_,_,rfl,a,b⟩ := h
  simpa only [List.append_assoc] using a.recorded.append b.recorded

theorem ToSelect.recorded {c : Context} {s : State} {old : CancelState} {abi : SelectABI} {p : Address}
    {trace : List Observation} {t : State}
    (h : ToSelect c s old abi p trace t) :
    Recorded c.base c.stop c.exports s trace t := by
  obtain ⟨_,_,_,_,_,rfl,a,b,d⟩ := h
  simpa only [List.append_assoc] using (a.recorded.append b.recorded).append d.recorded

theorem SelectRun.recorded {c : Context} {s : State} {old : CancelState} {abi : SelectABI} {p : Address}
    {x y : BitVec 32} {r : SelectCompletion due origin} {out : SelectOutput r}
    {tr : List Observation} {t : State}
    (h : SelectRun c s old abi p x y r out tr t) :
    Recorded c.base c.stop c.exports s tr t := by
  obtain ⟨_,_,_,_,_,rfl,a,_,b,d⟩ := h
  simpa only [List.append_assoc] using (a.recorded.append b.recorded).append d.recorded

end Timer

end Discv5.ShellReceive.MacOS.ARM64
