import Proofs.Discv5ShellReceiveMacOSArm64ReplayPause
import Proofs.Discv5ShellNowARM64SystemReplay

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


open Discv5.ShellNow.ARM64.System (Returned)
open Now (childState)
namespace Timer

variable {s t u : State} {api : Address} {exports : String → Address}
    {samples : ClockSamples} {tr more : Trace} {actions : List Action}

def Execution (s : State) (exports : String → Address) (api : Address) (samples : ClockSamples)
    (tr : Trace) (actions : List Action) (t : State) :=
  ∃ x, Segment s.pc (s.readReg64 .lr) s tr.start.entry (childState s) ∧
    Returned .macos (LocalCall.now.target s.pc) api (LocalCall.now.link s.pc)
      samples.first (childState s) tr.start.clock x ∧
    Replay s.pc (s.readReg64 .lr) exports x (tr.start.decision ++ tr.timed) actions t

theorem execution_of_begun (h : Begun s api exports samples tr.start tr.timed t) :
    ∃ actions, Execution s exports api samples tr actions t := by
  obtain ⟨_,⟨_,entry,now,next⟩,run⟩ := h
  obtain ⟨actions,body⟩ := next.recorded.append run
  exact ⟨actions,_,entry,now,body⟩

theorem clock_external {process : ProcessView} (e : WaitLoans s api exports process) :
    ExternalPC s.pc (childState s).pc := by
  obtain ⟨_,_,_,pc,live,mapped⟩ :=
    save_segment e.ordinary.idle.image e.save (Discv5.Bucket.ARM64.sp_aligned e.clock.aligned)
      e.frame e.live e.ordinary.idle.outside
  obtain ⟨_,childPC,_⟩ := local_call .now s.pc (s.readReg64 .lr) (entryState s)
    pc live (pc ▸ e.ordinary.idle.outside LocalCall.now.slot) mapped
  change (childState s).pc = _ at childPC
  rw [childPC]
  exact local_external .now (by decide)

theorem Execution.unique {process : ProcessView} (e : WaitLoans s api exports process)
    (layout : ExportLayout s.pc exports)
    (a : Execution s exports api samples tr actions t) (b : Execution s exports api samples more actions u)
    (left : ExternalPC s.pc t.pc) (right : ExternalPC s.pc u.pc) :
    tr.start.entry = more.start.entry ∧ tr.start.clock = more.start.clock ∧
      tr.start.decision ++ tr.timed = more.start.decision ++ more.timed ∧ t = u := by
  obtain ⟨x,front,first,run⟩ := a
  obtain ⟨y,other,second,last⟩ := b
  have lead := LinkedRun.unique front.block other.block (clock_external e) (clock_external e)
  obtain ⟨rfl,eq⟩ := first.unique second
  exact ⟨lead.1,eq,Series.unique (replay_rules layout) run last left.outside right.outside⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
