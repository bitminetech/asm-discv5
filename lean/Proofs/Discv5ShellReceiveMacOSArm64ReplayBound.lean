import Proofs.Discv5ShellReceiveMacOSArm64ReplayWalk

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

variable {s t u : State} {api : Address} {exports : String → Address}
    {samples : ClockSamples} {actions : List Action} {process : ProcessView}

variable {tr more : Trace}

theorem Execution.bounded (e : WaitLoans s api exports process) (layout : ExportLayout s.pc exports)
    (a : Execution s exports api samples tr actions t) (last : ExternalPC s.pc t.pc)
    {used : List Action} (part : Execution s exports api samples more used u)
    (fits : ∃ remaining, actions = used ++ remaining) :
    more.length ≤ tr.length ∧
    more.start.entry = tr.start.entry ∧ more.start.clock = tr.start.clock ∧
    ∃ suffix remaining, tr.start.decision ++ tr.timed = (more.start.decision ++ more.timed) ++ suffix ∧
      actions = used ++ remaining ∧ Replay s.pc (s.readReg64 .lr) exports u suffix remaining t := by
  obtain ⟨x,front,first,run⟩ := part
  obtain ⟨y,other,second,done⟩ := a
  have lead := (LinkedRun.unique front.block other.block (clock_external e) (clock_external e)).1
  obtain ⟨rfl,eq⟩ := first.unique second
  obtain ⟨suffix,remaining,trace,inputs,rest⟩ := Series.bounded (replay_rules layout)
    run done last.outside fits
  refine ⟨?_,lead,eq,suffix,remaining,trace,inputs,rest⟩
  have n := congrArg List.length trace
  simp only [List.length_append] at n
  simp only [Trace.length,StartTrace.length,lead,eq]
  omega

namespace Exchange

variable {i : Input} {v : State}

theorem pause_target (p : Pause i samples) (h : p.path tr v) :
    ∃ op : NativeService, v.pc = i.exports op.symbol := by
  cases p <;> simp only [PauseData.path] at h
  · obtain ⟨_,wait⟩ := h
    obtain ⟨_,_,_,_,_,_,pc,_⟩ := wait.run
    exact ⟨.common .poll,pc⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,recv⟩ := h
    obtain ⟨_,_,_,_,_,pc,_⟩ := recv.transfer
    exact ⟨.common .receive,pc⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,call,_⟩ := h
    exact ⟨.common .armQueue,call.target⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,call,_⟩ := h
    exact ⟨.common .poll,call.target⟩
  · obtain ⟨_,_,_,_,_,_,_,_,recv⟩ := h
    obtain ⟨_,_,_,_,_,pc,_⟩ := recv.transfer
    exact ⟨.common .receive,pc⟩
  · obtain ⟨_,_,_,_,_,_,_,_,call,_⟩ := h
    exact ⟨.common .select,call.target⟩
  · obtain ⟨_,_,_,_,_,_,_,_,recv⟩ := h
    obtain ⟨_,_,_,_,_,pc,_⟩ := recv.transfer
    exact ⟨.common .receive,pc⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
