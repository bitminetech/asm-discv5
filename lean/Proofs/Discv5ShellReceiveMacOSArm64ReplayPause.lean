import Proofs.Discv5ShellReceiveMacOSArm64ReplayTimer
import Proofs.Discv5ShellReceiveMacOSArm64ExchangeABI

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

theorem Suspended.recorded {slot : Nat} {op : NativeService} {c : Context} {i : Service.Site slot op}
    {s : State} {arg : Request} {trace : List Observation} {v : State}
    (h : Suspended c i s arg trace v) :
    Recorded c.base c.stop c.exports s trace v := by
  obtain ⟨_,eq,call⟩ := h.path
  rw [eq,h.state]
  exact call.recorded

theorem Receiving.recorded {s v : State} {exports : String → Address} {process : ProcessView}
    {req : ReceiveRequest} {tail : List Observation} {t : State}
    (h : Receiving s v exports process req tail t) :
    Recorded s.pc (s.readReg64 .lr) exports v tail t := h.transfer.recorded

theorem AtSingle.begun {s : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {samples : ClockSamples} {req : ReceiveRequest} {tr : Trace}
    {u v : State}
    (h : AtSingle s api exports process samples req tr u v) :
    Begun s api exports samples tr.start tr.timed v := by
  exact h.start.beginWith h.run.recorded

theorem SingleReceiving.begun {s : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {samples : ClockSamples} {req : ReceiveRequest}
    {flags : UInt16} {ready : flags ≠ 0} {out : PollOutput} {abi : ABICompletion}
    {tr : Trace} {t : State}
    (h : SingleReceiving s api exports process samples req flags ready out abi tr t) :
    Begun s api exports samples tr.start tr.timed t := by
  obtain ⟨_, _, _, _, v, _, eq, start, _, _, reply, recv⟩ := h
  have pc : v.pc = exports "_poll" := by
    obtain ⟨_,_,_,_,_,_,pc,_⟩ := start.run
    exact pc
  obtain ⟨w,first,body⟩ := start.begun
  rw [eq]
  exact ⟨w,first,((body.reply (.common .poll) pc abi (out.apply process v)).append
    reply.recorded).append recv.recorded⟩

theorem AtRegistration.begun {s : State} {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {due : Nat} {old : CancelState} {abi : SetupABI}
    {r : QueueOutput} {q : Queue} {tr : Trace} {v : State}
    (h : AtRegistration s api exports process samples due old abi r q tr v) :
    Begun s api exports samples tr.start tr.timed v := by
  obtain ⟨_, _, _, _, _, _, eq, a, b, d, _⟩ := h
  rw [eq]
  exact (a.begun.append b.recorded).append d.recorded

theorem AtPair.begun {s : State} {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {due : Nat} {old : CancelState} {abi : TimerABI}
    {r : QueueOutput} {q : Queue} {req : ReceiveRequest}
    {reg : Registration samples.origin due} {result : RegisterOutput reg} {tr : Trace} {z : State}
    (h : AtPair s api exports process samples due old abi r q req reg result tr z) :
    Begun s api exports samples tr.start tr.timed z := by
  obtain ⟨_, _, _, _, _, _, _, eq, a, b, d, _⟩ := h
  rw [eq]
  exact (a.begun.append b.recorded).append d.recorded

theorem AtSelectWait.begun {s : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {req : ReceiveRequest} {p : Address}
    {f : Fallback samples due q} {trace : Trace} {t : State}
    (h : AtSelectWait s api exports process req p f trace t) :
    Begun s api exports samples trace.start trace.timed t := by
  obtain ⟨_, _, _, _, _, eq, a, b, d, _⟩ := h
  rw [eq]
  exact (a.begun.append b.recorded).append d.recorded

theorem PairReceiving.begun {s : State} {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {due : Nat} {old : CancelState} {q : Queue} {abi : TimerABI}
    {r : QueueOutput} {reg : Registration samples.origin due} {result : RegisterOutput reg}
    {wait : ABICompletion} {p : PairPollResult due samples.origin} {response : PairOutput p}
    {req : ReceiveRequest} {tr : Trace} {t : State}
    (h : PairReceiving s api exports process samples due old q abi r reg result wait p response req tr t) :
    Begun s api exports samples tr.start tr.timed t := by
  obtain ⟨_, _, _, _, _, eq, a, b, d⟩ := h
  rw [eq]
  exact (a.begun.append b.recorded).append d.recorded

theorem SelectedReceiving.begun {s : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {req : ReceiveRequest} {p : Address} {f : Fallback samples due q}
    {timer : Bool} {response : SelectOutput (SelectCompletion.socket (due := due)
      (origin := samples.origin) timer)} {trace : Trace} {t : State}
    (h : SelectedReceiving s api exports process req p f timer response trace t) :
    Begun s api exports samples trace.start trace.timed t := by
  obtain ⟨_, _, _, _, _, eq, a, b, d⟩ := h
  rw [eq]
  exact (a.begun.append b.recorded).append d.recorded

namespace Exchange

variable {i : Input}

theorem BeforeTimer.begun {q : OpenQueue i} {samples : ClockSamples} {tr : Trace} {v : State}
    (h : BeforeTimer q samples tr v) :
    Begun i.s i.api i.exports samples tr.start tr.timed v := by
  obtain ⟨_, _, _, _, _, _, _, eq, a, b, d, f, g⟩ := h
  rw [eq]
  exact ((a.beginWith b.recorded).append d.recorded).append (f.recorded.append g.recorded)

theorem BeforeSelect.begun {r : Retry i samples due} {a : Allocation i r.queue} {tr : Trace} {v : State}
    (h : BeforeSelect r a tr v) :
    Begun i.s i.api i.exports samples tr.start tr.timed v := by
  obtain ⟨_, _, _, _, _, _, eq, a, b, d, f, _⟩ := h
  rw [eq]
  exact ((a.begun.append b.recorded).append d.recorded).append f.recorded

variable {tr : Trace} {v : State}

theorem pause_begun (p : Pause i samples) (h : p.path tr v) :
    Begun i.s i.api i.exports samples tr.start tr.timed v := by
  cases p <;> simp only [PauseData.path] at h
  · obtain ⟨_, a⟩ := h
    exact a.begun
  all_goals exact h.begun

theorem response_begun
    (r : Response i samples) (h : r.run tr v) : Begun i.s i.api i.exports samples tr.start tr.timed v := by
  cases r <;> simp only [ResponseData.run] at h
  case single => exact PollRun.begun h
  case pair =>
    unfold PairPath at h
    split at h <;> exact h.begun
  case selected _ _ _ _ selection _ _ =>
    cases selection <;> simp only [SelectPath] at h <;> exact h.begun
  all_goals exact h.begun

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
