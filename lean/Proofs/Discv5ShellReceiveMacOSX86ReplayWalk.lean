import Proofs.Discv5ShellReceiveMacOSX86Replay
import Proofs.Discv5ShellReceiveMacOSX86ExchangeABI
import Proofs.Discv5ShellNowX86_64MacOSDeterminism

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

theorem Walk.recorded (h : Walk base stop exports s xs t) : Recorded base stop exports s xs t := by
  induction h with
  | body run => exact run.recorded
  | stub member run => exact ⟨_, .finish (run.block member)⟩
  | endpoint entry target link _ run => exact ⟨_,Series.one (.endpoint target entry link run)⟩
  | native op pc abi r => exact ⟨_,Series.one (.native (op := op) (abi := abi) (result := r) pc)⟩
  | append _ _ a b => exact a.append b

namespace Timer

def Execution (s : Cpu) (exports : String → Val) (api : Val) (c : ClockReply)
    (tr : Trace) (actions : List Action) (t : Cpu) :=
  ∃ x, Segment s.rip (continuation s) s tr.entry (clockChild s) ∧
    Clock.Returned api (LocalCall.link s.rip .now) c (clockChild s) tr.clock x ∧
    Replay s.rip (continuation s) exports x (tr.dispatch ++ tr.timed) actions t

variable {tr more : Trace}

theorem Journey.recorded (h : Journey s exports api c tr t) :
    ∃ actions, Execution s exports api c tr actions t := by
  obtain ⟨_,_,entry,clock,branch,path⟩ := h
  obtain ⟨_,run⟩ := path.recorded
  exact ⟨_,_,entry,clock,Series.prepend branch.block run⟩

theorem clock_external (e : EntryLoans s exports) :
    ExternalPC s.rip (clockChild s).rip := by
  have pc : (prologue s).rip = pcAt s.rip LocalCall.now.slot := rfl
  have point : (clockChild s).rip = LocalCall.target s.rip .now :=
    (local_call .now s.rip _ pc e.live e.target).1
  rw [point]
  exact local_external .now (by decide)

theorem Execution.unique (e : EntryLoans s exports) (layout : ExportLayout s.rip exports)
    (a : Execution s exports api c tr actions t) (b : Execution s exports api c more actions u)
    (left : ExternalPC s.rip t.rip) (right : ExternalPC s.rip u.rip) :
    tr.entry = more.entry ∧ tr.clock = more.clock ∧
      tr.dispatch ++ tr.timed = more.dispatch ++ more.timed ∧ t = u := by
  obtain ⟨x,front,first,run⟩ := a
  obtain ⟨y,other,second,last⟩ := b
  have lead := LinkedRun.unique front.block other.block (clock_external e) (clock_external e)
  obtain ⟨rfl,eq⟩ := first.1.unique second.1 first.2 second.2
  exact ⟨lead.1,eq,Series.unique (replay_rules layout) run last left.outside right.outside⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
