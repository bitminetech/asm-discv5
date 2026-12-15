import Proofs.Discv5ShellReceiveMacOSArm64ReplayService
import Proofs.Discv5ShellReceiveMacOSArm64AmbientCleanup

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

namespace Cleanup

theorem CloseRun.recorded {c : Timer.Context} {s : State} {fd : UInt32} {abi : ABICompletion}
    {result : ServiceReturn} {trace : List Observation} {t : State}
    (h : CloseRun c s fd abi result trace t) :
    Recorded c.base c.stop c.exports s ([observe (invocationInstruction closeImage) s] ++ trace) t := by
  have member : closeImage ∈ armImages := List.getElem_mem (by decide : 21 < armImages.length)
  rw [h.resume]
  exact (h.transfer.recorded.append (h.stub.recorded member)).reply
    (.common .closeQueue) h.named abi result

theorem FinishRun.recorded {c : Timer.Context} {s : State} {fd : UInt32} {abi : ABICompletion}
    {r : CloseResult} {tr : List Observation} {t : State}
    (h : FinishRun c s fd abi r tr t) :
    Recorded c.base c.stop c.exports s tr t := by
  obtain ⟨_,rfl,a,b⟩ := h
  simpa only [List.append_assoc] using a.recorded.append b.recorded

theorem DirectRun.recorded {c : Timer.Context} {s : State} {abi : ABICompletion} {r : CloseResult}
    {trace : List Observation} {t : State}
    (h : DirectRun c s abi r trace t) :
    Recorded c.base c.stop c.exports s trace t := by
  obtain ⟨_,_,_,rfl,a,b⟩ := h
  simpa only [List.append_assoc] using a.recorded.append b.recorded

theorem FreeRun.recorded {c : Timer.Context} {s : State} {p : Address} {abi : FreeABI}
    {trace : List Observation} {t : State}
    (h : FreeRun c s p abi trace t) :
    Recorded c.base c.stop c.exports s trace t := by
  obtain ⟨_,_,_,rfl,a,b,d⟩ := h
  simpa only [List.append_assoc] using (a.recorded.append b.recorded).append d.recorded

theorem FreeClose.recorded {c : Timer.Context} {s : State} {p : Address} {free : FreeABI} {abi : ABICompletion}
    {r : CloseResult} {trace : List Observation} {t : State}
    (h : FreeClose c s p free abi r trace t) :
    Recorded c.base c.stop c.exports s trace t := by
  obtain ⟨_,_,_,_,_,rfl,a,b,d⟩ := h
  simpa only [List.append_assoc] using (a.recorded.append b.recorded).append d.recorded

end Cleanup

namespace Timer

open Cleanup (CloseResult FreeABI)

theorem LocalRun.recorded {c : Context} {s : State} {abi : ABICompletion} {r : CloseResult}
    {tr : List Observation} {t : State}
    (h : LocalRun c s abi r tr t) :
    Recorded c.base c.stop c.exports s tr t := by
  obtain ⟨_,rfl,a,_,b⟩ := h
  simpa only [List.append_assoc] using a.recorded.append b.recorded

theorem LocalFree.recorded {c : Context} {s : State} {p : Address} {free : FreeABI}
    {abi : ABICompletion} {r : CloseResult} {tr : List Observation} {t : State}
    (h : LocalFree c s p free abi r tr t) :
    Recorded c.base c.stop c.exports s tr t := by
  obtain ⟨_,rfl,a,_,b⟩ := h
  simpa only [List.append_assoc] using a.recorded.append b.recorded

theorem DisabledRelease.recorded {c : Context} {s : State} {old : CancelState} {q : Queue} {abi : ReleaseABI}
    {tr : List Observation} {t : State}
    (h : DisabledRelease c s old q abi tr t) :
    Recorded c.base c.stop c.exports s tr t := by
  obtain ⟨_,_,_,_,rfl,a,_,_,b,d⟩ := h
  simpa only [List.append_assoc] using (a.recorded.append b.recorded).append d.recorded

theorem ReleaseRun.recorded {c : Context} {s : State} {old : CancelState} {q : Queue} {abi : ReleaseABI}
    {tr : List Observation} {t : State}
    (h : ReleaseRun c s old q abi tr t) :
    Recorded c.base c.stop c.exports s tr t := by
  obtain ⟨_,_,_,rfl,a,b⟩ := h
  simpa only [List.append_assoc] using a.recorded.append b.recorded

theorem ReleaseIdle.recorded {c : Context} {s : State} {old : CancelState} {q : Queue} {abi : ReleaseABI}
    {trace : List Observation} {out : State}
    (h : ReleaseIdle c s old q abi trace out) :
    Recorded c.base c.stop c.exports s trace out := by
  obtain ⟨_,_,_,rfl,a,b⟩ := h
  simpa only [List.append_assoc] using a.recorded.append b.recorded

theorem ToDatagram.recorded {c : Context} {s : State} {old : CancelState} {q : Queue} {abi : ReleaseABI}
    {tr : List Observation} {t : State}
    (h : ToDatagram c s old q abi tr t) :
    Recorded c.base c.stop c.exports s tr t := by
  obtain ⟨_,_,rfl,a,b⟩ := h
  simpa only [List.append_assoc] using a.recorded.append b.recorded

theorem HeapRelease.recorded {c : Context} {s : State} {old : CancelState} {q : Queue} {p : Address}
    {free : FreeABI} {abi : ReleaseABI} {trace : List Observation} {t : State}
    (h : HeapRelease c s old q p free abi trace t) :
    Recorded c.base c.stop c.exports s trace t := by
  obtain ⟨_,_,_,_,_,_,rfl,a,b,_,_,d,e⟩ := h
  simpa only [List.append_assoc] using ((a.recorded.append b.recorded).append d.recorded).append e.recorded

theorem HeapToDatagram.recorded {c : Context} {s : State} {old : CancelState} {q : Queue} {p : Address}
    {free : FreeABI} {abi : ReleaseABI} {tr : List Observation} {t : State}
    (h : HeapToDatagram c s old q p free abi tr t) :
    Recorded c.base c.stop c.exports s tr t := by
  obtain ⟨_,_,rfl,a,b⟩ := h
  simpa only [List.append_assoc] using a.recorded.append b.recorded

theorem ReleasedIdle.recorded {c : Context} {s : State} {old : CancelState} {q : Queue} {p : Address}
    {free : FreeABI} {abi : ReleaseABI} {tr : List Observation} {out : State}
    (h : ReleasedIdle c s old q p free abi tr out) :
    Recorded c.base c.stop c.exports s tr out := by
  obtain ⟨_,_,_,rfl,a,b⟩ := h
  simpa only [List.append_assoc] using a.recorded.append b.recorded

theorem IdleAfterSelect.recorded {c : Context} {s : State} {old : CancelState} {q : Queue} {p : Address}
    {get : ABICompletion} {free : FreeABI} {abi : ReleaseABI} {trace : List Observation} {t : State}
    (h : IdleAfterSelect c s old q p get free abi trace t) :
    Recorded c.base c.stop c.exports s trace t := by
  cases h with
  | error read last => exact read.recorded.append last.recorded
  | expired last => exact last.recorded

theorem PairIdle.recorded {c : Context} {s : State} {old : CancelState} {q : Queue}
    {get : ABICompletion} {abi : ReleaseABI} {trace : List Observation} {t : State}
    (h : PairIdle c s old q get abi trace t) :
    Recorded c.base c.stop c.exports s trace t := by
  cases h with
  | failed read last => exact read.recorded.append last.recorded
  | expired last => exact last.recorded

theorem FailureRun.recorded {c : Context} {s : State} {old : CancelState} {q : Queue}
    {lookupABI : ABICompletion} {abi : ReleaseABI} {trace : List Observation} {t : State}
    (h : FailureRun c s old q lookupABI abi trace t) :
    Recorded c.base c.stop c.exports s trace t := by
  cases h with
  | syscall read last => exact read.recorded.append last.recorded
  | receipt last => exact last.recorded

theorem SetupRun.recorded {c : Context} {s : State} {old : CancelState} {abi : SetupABI} {r : QueueOutput}
    {trace : List Observation} {t : State}
    (h : SetupRun c s old abi r trace t) :
    Recorded c.base c.stop c.exports s trace t := by
  obtain ⟨_,_,_,_,_,rfl,a,b,d⟩ := h
  simpa only [List.append_assoc] using (a.recorded.append b.recorded).append d.recorded

theorem DropDisabled.recorded {c : Context} {s : State} {old : CancelState} {q : Queue}
    {get : ABICompletion} {abi : ReleaseABI} {tr : List Observation} {out : State}
    (h : DropDisabled c s old q get abi tr out) :
    Recorded c.base c.stop c.exports s tr out := by
  obtain ⟨_,_,_,_,_,_,rfl,a,b,d,f⟩ := h
  simpa only [List.append_assoc] using ((a.recorded.append b.recorded).append d.recorded).append f.recorded

theorem NoSet.recorded {c : Context} {s : State} {old : CancelState} {q : Queue} {err : UInt32}
    {choice : SetABI} {get : ABICompletion} {abi : ReleaseABI} {tr : List Observation} {out : State}
    (h : NoSet c s old q err choice get abi tr out) :
    Recorded c.base c.stop c.exports s tr out := by
  obtain ⟨_,_,_,rfl,a,b⟩ := h
  simpa only [List.append_assoc] using a.recorded.append b.recorded

end Timer

end Discv5.ShellReceive.MacOS.ARM64
