import Proofs.Discv5ShellReceiveMacOSArm64AmbientTimer
import Proofs.Discv5ShellReceiveMacOSArm64EnableBitmap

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

namespace Timer

variable {origin due : Nat}

variable {req : ReceiveRequest} {samples : ClockSamples} {q : Queue}

theorem Suspended.ambient {slot : Nat} {op : NativeService} {c : Context} {i : Service.Site slot op}
    {s : State} {arg : Request} {trace : List Observation} {v : State}
    (h : Suspended c i s arg trace v) :
    Ambient s v := by
  obtain ⟨_, _, call⟩ := h.path
  rw [h.state]
  exact call.ambient

theorem Receiving.ambient {s v : State} {exports : String → Address} {process : ProcessView}
    {req : ReceiveRequest} {tail : List Observation} {t : State}
    (h : Receiving s v exports process req tail t) :
    Ambient v t := by
  exact h.transfer.ambient

theorem AtSingle.safe {s : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {samples : ClockSamples} {req : ReceiveRequest} {tr : Trace}
    {u v : State}
    (h : AtSingle s api exports process samples req tr u v) :
    WaitLoans s api exports process → StartSafe s api tr.start v := by
  intro e
  exact (h.start.safe e).trans h.run.ambient

theorem SingleReceiving.safe {s : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {samples : ClockSamples} {req : ReceiveRequest}
    {flags : UInt16} {ready : flags ≠ 0} {out : PollOutput} {abi : ABICompletion}
    {tr : Trace} {t : State}
    (h : SingleReceiving s api exports process samples req flags ready out abi tr t) :
    WaitLoans s api exports process → StartSafe s api tr.start t := by
  intro e
  obtain ⟨_, _, _, _, v, _, _, start, _, _, reply, recv⟩ := h
  exact ((start.safe e).trans ((resume_ambient v _ _).trans reply.ambient)).trans recv.ambient

theorem AtRegistration.safe {s : State} {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {due : Nat} {old : CancelState} {abi : SetupABI}
    {r : QueueOutput} {q : Queue} {tr : Trace} {v : State}
    (h : AtRegistration s api exports process samples due old abi r q tr v) :
    WaitLoans s api exports process → StartSafe s api tr.start v := by
  intro e
  obtain ⟨_, _, _, _, _, _, _, a, b, d, _⟩ := h
  exact ((a.safe e).trans b.ambient).trans d.ambient

theorem AtPair.safe {s : State} {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {due : Nat} {old : CancelState} {abi : TimerABI}
    {r : QueueOutput} {q : Queue} {req : ReceiveRequest}
    {reg : Registration samples.origin due} {result : RegisterOutput reg} {tr : Trace} {z : State}
    (h : AtPair s api exports process samples due old abi r q req reg result tr z) :
    WaitLoans s api exports process → StartSafe s api tr.start z := by
  intro e
  obtain ⟨_, _, _, _, _, _, _, _, a, b, d, _⟩ := h
  exact ((a.safe e).trans b.ambient).trans d.ambient

theorem AtSelectWait.safe {s : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {req : ReceiveRequest} {p : Address}
    {f : Fallback samples due q} {trace : Trace} {t : State}
    (h : AtSelectWait s api exports process req p f trace t) :
    WaitLoans s api exports process → StartSafe s api trace.start t := by
  intro e
  obtain ⟨_, _, _, _, _, _, a, b, d, _⟩ := h
  exact ((a.safe e).trans b.ambient).trans d.ambient

theorem PairReceiving.safe {s : State} {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {due : Nat} {old : CancelState} {q : Queue} {abi : TimerABI}
    {r : QueueOutput} {reg : Registration samples.origin due} {result : RegisterOutput reg}
    {wait : ABICompletion} {p : PairPollResult due samples.origin} {response : PairOutput p}
    {req : ReceiveRequest} {tr : Trace} {t : State}
    (h : PairReceiving s api exports process samples due old q abi r reg result wait p response req tr t) :
    WaitLoans s api exports process → StartSafe s api tr.start t := by
  intro e
  obtain ⟨_, _, _, _, _, _, a, b, d⟩ := h
  exact ((a.safe e).trans b.ambient).trans d.ambient

theorem SelectedReceiving.safe {s : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {req : ReceiveRequest} {p : Address} {f : Fallback samples due q}
    {timer : Bool} {response : SelectOutput (SelectCompletion.socket (due := due)
      (origin := samples.origin) timer)} {trace : Trace} {t : State}
    (h : SelectedReceiving s api exports process req p f timer response trace t) :
    WaitLoans s api exports process → StartSafe s api trace.start t := by
  intro e
  obtain ⟨_, _, _, _, _, _, a, b, d⟩ := h
  exact ((a.safe e).trans b.ambient).trans d.ambient

namespace Exchange

variable {i : Input}

theorem BeforeTimer.safe {q : OpenQueue i} {samples : ClockSamples} {tr : Trace} {v : State}
    (h : BeforeTimer q samples tr v) :
    WaitLoans i.s i.api i.exports i.process → StartSafe i.s i.api tr.start v := by
  intro e
  obtain ⟨_, _, _, _, _, _, _, _, a, b, d, f, g⟩ := h
  exact ((((a.safe e).trans b.ambient).trans d.ambient).trans f.ambient).trans g.ambient

theorem BeforeSelect.safe {r : Retry i samples due} {a : Allocation i r.queue} {tr : Trace} {v : State}
    (h : BeforeSelect r a tr v) :
    WaitLoans i.s i.api i.exports i.process → StartSafe i.s i.api tr.start v := by
  intro e
  obtain ⟨_, _, _, _, _, _, _, a, b, d, f, _⟩ := h
  exact (((a.safe e).trans b.ambient).trans d.ambient).trans f.ambient

theorem pause_safe {tr : Trace} {t : State} (e : WaitLoans i.s i.api i.exports i.process)
    (p : Pause i samples) (h : p.path tr t) : StartSafe i.s i.api tr.start t := by
  cases p <;> simp only [PauseData.path] at h
  · obtain ⟨_, a⟩ := h
    exact a.safe e
  all_goals exact h.safe e

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
