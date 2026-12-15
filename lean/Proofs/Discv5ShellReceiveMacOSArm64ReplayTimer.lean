import Proofs.Discv5ShellReceiveMacOSArm64ReplayPacket
import Proofs.Discv5ShellReceiveMacOSArm64AmbientTimer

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


variable {s t u v : State} {base stop api : Address} {exports : String → Address}
    {tr : List Observation} {process : ProcessView}
    {params : ClockInputs} {abi clock : ABICompletion} {samples : ClockSamples}

theorem ScaleRun.recorded (h : ScaleRun base stop exports s params abi tr t) :
    Recorded base stop exports s tr t := by
  obtain ⟨_,_,_,rfl,front,stub,pc,_,tail,_⟩ := h
  let v := timebaseArgs s
  have member : timebaseImport ∈ armImages := List.getElem_mem (by decide : 0 < armImages.length)
  exact ((front.recorded.append (stub.recorded member)).reply .timebase pc abi
    (timebaseReturn v.mem (v.sp + 216) params.numerator params.denominator)).append tail.recorded

theorem FutureRun.recorded (h : FutureRun base stop exports s abi tr t) :
    Recorded base stop exports s tr t := by
  obtain ⟨_,_,rfl,front,stub,pc,_,tail,_⟩ := h
  have member : continuousImport ∈ armImages := List.getElem_mem (by decide : 1 < armImages.length)
  exact ((front.recorded.append (stub.recorded member)).reply .continuous pc abi
    ⟨abi.value,s.mem⟩).append tail.recorded

theorem DecisionRun.recorded (h : DecisionRun base stop exports s params abi clock tr t) :
    Recorded base stop exports s tr t := by
  obtain ⟨_,_,_,rfl,scale,last⟩ := h
  split at last
  · exact scale.recorded.append last.recorded
  · rw [last.2,last.1,List.append_nil]
    exact scale.recorded

def Begun (s : State) (api : Address) (exports : String → Address) (samples : ClockSamples)
    (start : StartTrace) (timed : List Observation) (v : State) :=
  ∃ u, StartRun s api exports samples start u ∧ Recorded s.pc (s.readReg64 .lr) exports u timed v

theorem Begun.append {start : StartTrace} {a b : List Observation}
    (h : Begun s api exports samples start a u)
    (g : Recorded s.pc (s.readReg64 .lr) exports u b t) :
    Begun s api exports samples start (a ++ b) t := by
  obtain ⟨w,entry,run⟩ := h
  exact ⟨w,entry,run.append g⟩

theorem StartRun.beginWith {start : StartTrace} (h : StartRun s api exports samples start u)
    (g : Recorded s.pc (s.readReg64 .lr) exports u tr t) : Begun s api exports samples start tr t :=
  ⟨_,h,g⟩

namespace Timer

variable {req : ReceiveRequest} {q : Queue}

theorem Setup.begun {s : State} {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {due : Nat} {old : CancelState} {abi : SetupABI} {r : QueueOutput}
    {tr : Trace} {u t : State}
    (h : Setup s api exports process samples due old abi r tr u t) :
    Begun s api exports samples tr.start tr.timed t := by
  exact h.start.beginWith h.timed.recorded

theorem RegistrationRun.begun {s : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {samples : ClockSamples} {due : Nat} {old : CancelState}
    {abi : SetupABI} {r : QueueOutput} {registration : Registration samples.origin due}
    {response : RegisterOutput registration} {choice : ABICompletion}
    {tr : Trace} {u t v : State}
    (h : RegistrationRun s api exports process samples due old abi r registration response choice tr u t v) :
    Begun s api exports samples tr.start tr.timed v := by
  obtain ⟨_, _, eq, a, b⟩ := h.setup
  rw [eq]
  exact a.begun.append b.recorded

theorem ThroughPoll.begun {s : State} {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {due : Nat} {old : CancelState} {abi : TimerABI} {r : QueueOutput}
    {reg : Registration samples.origin due} {result : RegisterOutput reg} {wait : ABICompletion}
    {response : PairPollResult due samples.origin} {out : PairOutput response}
    {trace : Trace} {z : State}
    (h : ThroughPoll s api exports process samples due old abi r reg result wait response out trace z) :
    Begun s api exports samples trace.start trace.timed z := by
  obtain ⟨_, _, _, _, _, eq, a, b, _⟩ := h.run
  rw [eq]
  exact a.begun.append b.recorded

theorem IdleRun.begun {s : State} {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {due : Nat} {old : CancelState} {q : Queue} {abi : TimerABI}
    {r : QueueOutput} {reg : Registration samples.origin due} {result : RegisterOutput reg}
    {wait : ABICompletion} {p : PairPollResult due samples.origin} {reply : PairOutput p}
    {tr : Trace} {out : State}
    (h : IdleRun s api exports process samples due old q abi r reg result wait p reply tr out) :
    Begun s api exports samples tr.start tr.timed out := by
  obtain ⟨_, _, _, eq, a, b⟩ := h
  rw [eq]
  exact a.begun.append b.recorded

theorem TimedReceive.begun {s : State} {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {due : Nat} {old : CancelState} {q : Queue} {abi : TimerABI}
    {r : QueueOutput} {reg : Registration samples.origin due} {result : RegisterOutput reg}
    {wait : ABICompletion} {p : PairPollResult due samples.origin} {response : PairOutput p}
    {receive : ABICompletion} {reply : NativeReceive req} {tr : Trace} {out : State}
    (h : TimedReceive s api exports process samples due old q abi r reg result wait p response receive reply tr out) :
    Begun s api exports samples tr.start tr.timed out := by
  obtain ⟨_, _, _, _, _, eq, a, b, d⟩ := h
  rw [eq]
  exact (a.begun.append b.recorded).append d.recorded

theorem ThroughSelect.begun {s : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {req : ReceiveRequest} {p : Address}
    {f : Fallback samples due q} {r : SelectCompletion due samples.origin} {out : SelectOutput r}
    {trace : Trace} {t : State}
    (h : ThroughSelect s api exports process req p f r out trace t) :
    Begun s api exports samples trace.start trace.timed t := by
  obtain ⟨_, _, _, eq, a, b, _⟩ := h
  rw [eq]
  exact a.begun.append b.recorded

theorem SelectedIdle.begun {s : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {req : ReceiveRequest} {p : Address} {f : Fallback samples due q}
    {r : SelectCompletion due samples.origin} {out : SelectOutput r} {trace : Trace} {t : State}
    (h : SelectedIdle s api exports process req p f r out trace t) :
    Begun s api exports samples trace.start trace.timed t := by
  obtain ⟨_, _, _, eq, a, b⟩ := h
  rw [eq]
  exact a.begun.append b.recorded

theorem SelectedReceive.begun {s : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {p : Address} {f : Fallback samples due q}
    {timer : Bool} {response : SelectOutput (SelectCompletion.socket (due := due)
      (origin := samples.origin) timer)}
    {receive : ABICompletion} {reply : NativeReceive req} {trace : Trace} {t : State}
    (h : SelectedReceive s api exports process p f timer response receive reply trace t) :
    Begun s api exports samples trace.start trace.timed t := by
  obtain ⟨_, _, _, _, _, eq, a, b, d⟩ := h
  rw [eq]
  exact (a.begun.append b.recorded).append d.recorded

theorem PollRun.begun {s : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {samples : ClockSamples} {choices : PollCalls}
    {poll : SocketPoll (samples.wait s)} {req : ReceiveRequest} {reply : NativeReceive req}
    {trace : PollTrace} {out : State}
    (h : PollRun s api exports process samples choices poll reply trace out) :
    Begun s api exports samples trace.start trace.tail out := by
  obtain ⟨_, a, b⟩ := h
  exact a.beginWith b.recorded

theorem AllocationFailure.begun {s : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {samples : ClockSamples} {old : CancelState} {abi : FailureABI}
    {r : QueueOutput} {tr : Trace} {out : State}
    (h : AllocationFailure s api exports process samples old abi r tr out) :
    Begun s api exports samples tr.start tr.timed out := by
  obtain ⟨_, a, b⟩ := h
  exact a.beginWith b.recorded

theorem RegisterFailure.begun {s : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {samples : ClockSamples} {due : Nat} {old : CancelState}
    {q : Queue} {abi : TimerABI} {r : QueueOutput} {reg : Registration samples.origin due}
    {result : RegisterOutput reg} {tr : Trace} {out : State}
    (h : RegisterFailure s api exports process samples due old q abi r reg result tr out) :
    Begun s api exports samples tr.start tr.timed out := by
  obtain ⟨_, _, _, _, _, eq, a, b⟩ := h
  rw [eq]
  exact a.begun.append b.recorded

theorem WithoutSet.begun {s : State} {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {due : Nat} {old : CancelState} {q : Queue} {abi : TimerABI}
    {r : QueueOutput} {reg : Registration samples.origin due} {result : RegisterOutput reg}
    {wait : ABICompletion} {p : PairPollResult due samples.origin} {reply : PairOutput p}
    {choice : SetABI} {err : UInt32} {tr : Trace} {out : State}
    (h : WithoutSet s api exports process samples due old q abi r reg result wait p reply choice err tr out) :
    Begun s api exports samples tr.start tr.timed out := by
  obtain ⟨_, _, _, eq, a, b⟩ := h
  rw [eq]
  exact a.begun.append b.recorded

end Timer

end Discv5.ShellReceive.MacOS.ARM64
