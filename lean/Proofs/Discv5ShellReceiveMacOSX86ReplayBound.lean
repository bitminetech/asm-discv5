import Proofs.Discv5ShellReceiveMacOSX86ReplayWalk

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

namespace Timer

variable {tr more : Trace}

theorem Execution.bounded (e : EntryLoans s exports) (layout : ExportLayout s.rip exports)
    (a : Execution s exports api c tr actions t) (last : ExternalPC s.rip t.rip)
    {used : List Action} (part : Execution s exports api c more used u)
    (fits : ∃ remaining, actions = used ++ remaining) :
    more.length ≤ tr.length ∧
    more.entry = tr.entry ∧ more.clock = tr.clock ∧
    ∃ suffix remaining, tr.dispatch ++ tr.timed = (more.dispatch ++ more.timed) ++ suffix ∧
      actions = used ++ remaining ∧ Replay s.rip (continuation s) exports u suffix remaining t := by
  obtain ⟨x,front,first,run⟩ := part
  obtain ⟨y,other,second,done⟩ := a
  have lead := (LinkedRun.unique front.block other.block (clock_external e) (clock_external e)).1
  obtain ⟨rfl,eq⟩ := first.1.unique second.1 first.2 second.2
  obtain ⟨suffix,remaining,trace,inputs,rest⟩ := Series.bounded (replay_rules layout)
    run done last.outside fits
  refine ⟨?_,lead,eq,suffix,remaining,trace,inputs,rest⟩
  have n := congrArg List.length trace
  simp only [List.length_append] at n
  simp only [Trace.length,lead,eq]
  omega

namespace Exchange

variable {i : Input} {v : Cpu}

theorem pause_target (p : Pause i c) (h : p.path tr v) :
    ∃ op : Service, v.rip = i.exports op.symbol := by
  cases p <;> simp only [PauseData.path] at h
  · obtain ⟨_,⟨_,_,_,_,_,wait⟩,rfl⟩ := h
    obtain ⟨_,_,entry,_⟩ := wait
    exact ⟨.poll,entry.poll⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,pc,_⟩ := h
    exact ⟨.receive,pc⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,call⟩ := h
    exact ⟨.armQueue,call.symbol⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,call⟩ := h
    exact ⟨.poll,call.symbol⟩
  · obtain ⟨_,_,_,_,_,_,_,_,pc,_⟩ := h
    exact ⟨.receive,pc⟩
  · obtain ⟨_,_,_,_,_,_,_,_,call⟩ := h
    exact ⟨.select,call.symbol⟩
  · obtain ⟨_,_,_,_,_,_,_,_,pc,_⟩ := h
    exact ⟨.receive,pc⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
