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

namespace Timer

variable {origin due : Nat}

variable {req : ReceiveRequest} {samples : ClockSamples} {q : Queue}

theorem SetupRun.ambient {c : Context} {s : State} {old : CancelState} {abi : SetupABI} {r : QueueOutput}
    {trace : List Observation} {t : State}
    (h : SetupRun c s old abi r trace t) :
    Ambient s t := by
  obtain ⟨_,_,_,_,_,_,a,b,d⟩ := h
  exact (a.ambient.trans b.ambient).trans d.ambient

theorem DropDisabled.ambient {c : Context} {s : State} {old : CancelState} {q : Queue}
    {get : ABICompletion} {abi : ReleaseABI} {tr : List Observation} {out : State}
    (h : DropDisabled c s old q get abi tr out) :
    Ambient s out := by
  obtain ⟨_,_,_,_,_,_,_,a,b,d,f⟩ := h
  exact ((a.ambient.trans b.ambient).trans d.ambient).trans f.ambient

theorem NoSet.ambient {c : Context} {s : State} {old : CancelState} {q : Queue} {err : UInt32}
    {choice : SetABI} {get : ABICompletion} {abi : ReleaseABI} {tr : List Observation} {out : State}
    (h : NoSet c s old q err choice get abi tr out) :
    Ambient s out := by
  obtain ⟨_,_,_,_,a,b⟩ := h
  exact a.ambient.trans b.ambient

theorem Setup.safe {s : State} {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {due : Nat} {old : CancelState} {abi : SetupABI} {r : QueueOutput}
    {tr : Trace} {u t : State}
    (h : Setup s api exports process samples due old abi r tr u t) :
    WaitLoans s api exports process → StartSafe s api tr.start t := by
  intro e
  exact (h.start.safe e).trans h.timed.ambient

theorem RegistrationRun.safe {s : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {samples : ClockSamples} {due : Nat} {old : CancelState}
    {abi : SetupABI} {r : QueueOutput} {registration : Registration samples.origin due}
    {response : RegisterOutput registration} {choice : ABICompletion}
    {tr : Trace} {u t v : State}
    (h : RegistrationRun s api exports process samples due old abi r registration response choice tr u t v) :
    WaitLoans s api exports process → StartSafe s api tr.start v := by
  intro e
  obtain ⟨_, _, _, a, b⟩ := h.setup
  exact (a.safe e).trans b.ambient

theorem ThroughPoll.safe {s : State} {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {due : Nat} {old : CancelState} {abi : TimerABI} {r : QueueOutput}
    {reg : Registration samples.origin due} {result : RegisterOutput reg} {wait : ABICompletion}
    {response : PairPollResult due samples.origin} {out : PairOutput response}
    {trace : Trace} {z : State}
    (h : ThroughPoll s api exports process samples due old abi r reg result wait response out trace z) :
    WaitLoans s api exports process → StartSafe s api trace.start z := by
  intro e
  obtain ⟨_, _, _, _, _, _, a, b, _⟩ := h.run
  exact (a.safe e).trans b.ambient

theorem IdleRun.safe {s : State} {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {due : Nat} {old : CancelState} {q : Queue} {abi : TimerABI}
    {r : QueueOutput} {reg : Registration samples.origin due} {result : RegisterOutput reg}
    {wait : ABICompletion} {p : PairPollResult due samples.origin} {reply : PairOutput p}
    {tr : Trace} {out : State}
    (h : IdleRun s api exports process samples due old q abi r reg result wait p reply tr out) :
    WaitLoans s api exports process → StartSafe s api tr.start out := by
  intro e
  obtain ⟨_, _, _, _, a, b⟩ := h
  exact (a.safe e).trans b.ambient

theorem TimedReceive.safe {s : State} {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {due : Nat} {old : CancelState} {q : Queue} {abi : TimerABI}
    {r : QueueOutput} {reg : Registration samples.origin due} {result : RegisterOutput reg}
    {wait : ABICompletion} {p : PairPollResult due samples.origin} {response : PairOutput p}
    {receive : ABICompletion} {reply : NativeReceive req} {tr : Trace} {out : State}
    (h : TimedReceive s api exports process samples due old q abi r reg result wait p response receive reply tr out) :
    WaitLoans s api exports process → StartSafe s api tr.start out := by
  intro e
  obtain ⟨_, _, _, _, _, _, a, b, d⟩ := h
  exact ((a.safe e).trans b.ambient).trans d.ambient

theorem ThroughSelect.safe {s : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {req : ReceiveRequest} {p : Address}
    {f : Fallback samples due q} {r : SelectCompletion due samples.origin} {out : SelectOutput r}
    {trace : Trace} {t : State}
    (h : ThroughSelect s api exports process req p f r out trace t) :
    WaitLoans s api exports process → StartSafe s api trace.start t := by
  intro e
  obtain ⟨_, _, _, _, a, b, _⟩ := h
  exact (a.safe e).trans b.ambient

theorem SelectedIdle.safe {s : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {req : ReceiveRequest} {p : Address} {f : Fallback samples due q}
    {r : SelectCompletion due samples.origin} {out : SelectOutput r} {trace : Trace} {t : State}
    (h : SelectedIdle s api exports process req p f r out trace t) :
    WaitLoans s api exports process → StartSafe s api trace.start t := by
  intro e
  obtain ⟨_, _, _, _, a, b⟩ := h
  exact (a.safe e).trans b.ambient

theorem SelectedReceive.safe {s : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {p : Address} {f : Fallback samples due q}
    {timer : Bool} {response : SelectOutput (SelectCompletion.socket (due := due)
      (origin := samples.origin) timer)}
    {receive : ABICompletion} {reply : NativeReceive req} {trace : Trace} {t : State}
    (h : SelectedReceive s api exports process p f timer response receive reply trace t) :
    WaitLoans s api exports process → StartSafe s api trace.start t := by
  intro e
  obtain ⟨_, _, _, _, _, _, a, b, d⟩ := h
  exact ((a.safe e).trans b.ambient).trans d.ambient

theorem PollRun.safe {s : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {samples : ClockSamples} {choices : PollCalls}
    {poll : SocketPoll (samples.wait s)} {req : ReceiveRequest} {reply : NativeReceive req}
    {trace : PollTrace} {out : State}
    (h : PollRun s api exports process samples choices poll reply trace out) :
    WaitLoans s api exports process → StartSafe s api trace.start out := by
  intro e
  obtain ⟨_, a, b⟩ := h
  exact (a.safe e).trans b.ambient

theorem AllocationFailure.safe {s : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {samples : ClockSamples} {old : CancelState} {abi : FailureABI}
    {r : QueueOutput} {tr : Trace} {out : State}
    (h : AllocationFailure s api exports process samples old abi r tr out) :
    WaitLoans s api exports process → StartSafe s api tr.start out := by
  intro e
  obtain ⟨_, a, b⟩ := h
  exact (a.safe e).trans b.ambient

theorem RegisterFailure.safe {s : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {samples : ClockSamples} {due : Nat} {old : CancelState}
    {q : Queue} {abi : TimerABI} {r : QueueOutput} {reg : Registration samples.origin due}
    {result : RegisterOutput reg} {tr : Trace} {out : State}
    (h : RegisterFailure s api exports process samples due old q abi r reg result tr out) :
    WaitLoans s api exports process → StartSafe s api tr.start out := by
  intro e
  obtain ⟨_, _, _, _, _, _, a, b⟩ := h
  exact (a.safe e).trans b.ambient

theorem WithoutSet.safe {s : State} {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {due : Nat} {old : CancelState} {q : Queue} {abi : TimerABI}
    {r : QueueOutput} {reg : Registration samples.origin due} {result : RegisterOutput reg}
    {wait : ABICompletion} {p : PairPollResult due samples.origin} {reply : PairOutput p}
    {choice : SetABI} {err : UInt32} {tr : Trace} {out : State}
    (h : WithoutSet s api exports process samples due old q abi r reg result wait p reply choice err tr out) :
    WaitLoans s api exports process → StartSafe s api tr.start out := by
  intro e
  obtain ⟨_, _, _, _, a, b⟩ := h
  exact (a.safe e).trans b.ambient

end Timer

end Discv5.ShellReceive.MacOS.ARM64
