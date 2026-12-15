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

namespace Cleanup

theorem CloseRun.ambient {c : Timer.Context} {s : State} {fd : UInt32} {abi : ABICompletion}
    {result : ServiceReturn} {trace : List Observation} {t : State}
    (h : CloseRun c s fd abi result trace t) :
    Ambient s t := by
  have member : closeImage ∈ armImages := List.getElem_mem (by decide : 21 < armImages.length)
  rw [h.resume]
  exact h.transfer.ambient.trans ((h.stub.ambient member).trans (resume_ambient _ abi result))

theorem FinishRun.ambient {c : Timer.Context} {s : State} {fd : UInt32} {abi : ABICompletion}
    {r : CloseResult} {tr : List Observation} {t : State}
    (h : FinishRun c s fd abi r tr t) :
    Ambient s t := by
  obtain ⟨_,_,a,b⟩ := h
  exact a.ambient.trans b.ambient

theorem DirectRun.ambient {c : Timer.Context} {s : State} {abi : ABICompletion} {r : CloseResult}
    {trace : List Observation} {t : State}
    (h : DirectRun c s abi r trace t) :
    Ambient s t := by
  obtain ⟨_,_,_,_,a,b⟩ := h
  exact a.ambient.trans b.ambient

theorem FreeRun.ambient {c : Timer.Context} {s : State} {p : Address} {abi : FreeABI}
    {trace : List Observation} {t : State}
    (h : FreeRun c s p abi trace t) :
    Ambient s t := by
  obtain ⟨_,_,_,_,a,b,d⟩ := h
  exact (a.ambient.trans b.ambient).trans d.ambient

theorem FreeClose.ambient {c : Timer.Context} {s : State} {p : Address} {free : FreeABI} {abi : ABICompletion}
    {r : CloseResult} {trace : List Observation} {t : State}
    (h : FreeClose c s p free abi r trace t) :
    Ambient s t := by
  obtain ⟨_,_,_,_,_,_,a,b,d⟩ := h
  exact (a.ambient.trans b.ambient).trans d.ambient

end Cleanup

namespace Timer

open Cleanup (CloseResult FreeABI)

theorem LocalRun.ambient {c : Context} {s : State} {abi : ABICompletion} {r : CloseResult}
    {tr : List Observation} {t : State}
    (h : LocalRun c s abi r tr t) :
    Ambient s t := by
  obtain ⟨_,_,a,_,b⟩ := h
  exact a.ambient.trans b.ambient

theorem LocalFree.ambient {c : Context} {s : State} {p : Address} {free : FreeABI}
    {abi : ABICompletion} {r : CloseResult} {tr : List Observation} {t : State}
    (h : LocalFree c s p free abi r tr t) :
    Ambient s t := by
  obtain ⟨_,_,a,_,b⟩ := h
  exact a.ambient.trans b.ambient

theorem DisabledRelease.ambient {c : Context} {s : State} {old : CancelState} {q : Queue} {abi : ReleaseABI}
    {tr : List Observation} {t : State}
    (h : DisabledRelease c s old q abi tr t) :
    Ambient s t := by
  obtain ⟨_,_,_,_,_,a,_,_,b,d⟩ := h
  exact (a.ambient.trans b.ambient).trans d.ambient

theorem ReleaseRun.ambient {c : Context} {s : State} {old : CancelState} {q : Queue} {abi : ReleaseABI}
    {tr : List Observation} {t : State}
    (h : ReleaseRun c s old q abi tr t) :
    Ambient s t := by
  obtain ⟨_,_,_,_,a,b⟩ := h
  exact a.ambient.trans b.ambient

theorem ReleaseIdle.ambient {c : Context} {s : State} {old : CancelState} {q : Queue} {abi : ReleaseABI}
    {trace : List Observation} {out : State}
    (h : ReleaseIdle c s old q abi trace out) :
    Ambient s out := by
  obtain ⟨_,_,_,_,a,b⟩ := h
  exact a.ambient.trans b.ambient

theorem ToDatagram.ambient {c : Context} {s : State} {old : CancelState} {q : Queue} {abi : ReleaseABI}
    {tr : List Observation} {t : State}
    (h : ToDatagram c s old q abi tr t) :
    Ambient s t := by
  obtain ⟨_,_,_,a,b⟩ := h
  exact a.ambient.trans b.ambient

theorem HeapRelease.ambient {c : Context} {s : State} {old : CancelState} {q : Queue} {p : Address}
    {free : FreeABI} {abi : ReleaseABI} {trace : List Observation} {t : State}
    (h : HeapRelease c s old q p free abi trace t) :
    Ambient s t := by
  obtain ⟨_,_,_,_,_,_,_,a,b,_,_,d,e⟩ := h
  exact ((a.ambient.trans b.ambient).trans d.ambient).trans e.ambient

theorem HeapToDatagram.ambient {c : Context} {s : State} {old : CancelState} {q : Queue} {p : Address}
    {free : FreeABI} {abi : ReleaseABI} {tr : List Observation} {t : State}
    (h : HeapToDatagram c s old q p free abi tr t) :
    Ambient s t := by
  obtain ⟨_,_,_,a,b⟩ := h
  exact a.ambient.trans b.ambient

theorem ReleasedIdle.ambient {c : Context} {s : State} {old : CancelState} {q : Queue} {p : Address}
    {free : FreeABI} {abi : ReleaseABI} {tr : List Observation} {out : State}
    (h : ReleasedIdle c s old q p free abi tr out) :
    Ambient s out := by
  obtain ⟨_,_,_,_,a,b⟩ := h
  exact a.ambient.trans b.ambient

theorem IdleAfterSelect.ambient {c : Context} {s : State} {old : CancelState} {q : Queue} {p : Address}
    {get : ABICompletion} {free : FreeABI} {abi : ReleaseABI} {trace : List Observation} {t : State}
    (h : IdleAfterSelect c s old q p get free abi trace t) :
    Ambient s t := by
  cases h with
  | error read last => exact read.ambient.trans last.ambient
  | expired last => exact last.ambient

theorem PairIdle.ambient {c : Context} {s : State} {old : CancelState} {q : Queue}
    {get : ABICompletion} {abi : ReleaseABI} {trace : List Observation} {t : State}
    (h : PairIdle c s old q get abi trace t) :
    Ambient s t := by
  cases h with
  | failed read last => exact read.ambient.trans last.ambient
  | expired last => exact last.ambient

theorem FailureRun.ambient {c : Context} {s : State} {old : CancelState} {q : Queue}
    {lookupABI : ABICompletion} {abi : ReleaseABI} {trace : List Observation} {t : State}
    (h : FailureRun c s old q lookupABI abi trace t) :
    Ambient s t := by
  cases h with
  | syscall read last => exact read.ambient.trans last.ambient
  | receipt last => exact last.ambient

end Timer

end Discv5.ShellReceive.MacOS.ARM64
