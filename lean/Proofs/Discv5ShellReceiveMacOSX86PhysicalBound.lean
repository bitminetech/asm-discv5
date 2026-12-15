import Proofs.Discv5ShellReceiveMacOSX86Physical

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
variable {binder : Val} {edits : ByteEdits} {schedule used : List Binding.Event}


theorem loaded_child (e : EntryLoans s exports)
    (edits : ByteEdits) : ExternalPC s.rip (changeBytes edits (clockChild s)).rip :=
  ByteEdits.preserve (put := patch) (P := fun v : Cpu => ExternalPC s.rip v.rip) (clock_external e)
    (fun _ prev _ _ => prev)

theorem Physical.bounded (e : EntryLoans s exports)
    (loader : ExternalPC s.rip binder) (layout : ExportLayout s.rip exports)
    (h : Physical s exports api binder c edits tr xs schedule t)
    (last : ExternalPC s.rip t.rip)
    (part : Physical s exports api binder c edits more ys used u)
    (fits : ∃ suffix, schedule = used ++ suffix) :
    more.entry = tr.entry ∧ more.clock = tr.clock ∧ ys.length ≤ xs.length ∧
      ∃ suffix remaining, xs = ys ++ suffix ∧ schedule = used ++ remaining ∧
        Binding.Run s.rip (continuation s) binder exports u suffix remaining t := by
  obtain ⟨front,_,first,run⟩ := part
  obtain ⟨other,_,second,done⟩ := h
  have child := loaded_child e edits
  have lead := (LinkedRun.unique front other child child).1
  obtain ⟨rfl,eq⟩ := first.1.unique second.1 first.2 second.2
  obtain ⟨suffix,remaining,trace,inputs,rest⟩ := Series.bounded
    (Binding.rules loader layout) run done last.outside fits
  exact ⟨lead,eq,by rw [trace,List.length_append]; omega,suffix,remaining,trace,inputs,rest⟩

theorem Physical.unique (e : EntryLoans s exports)
    (loader : ExternalPC s.rip binder) (layout : ExportLayout s.rip exports)
    (h : Physical s exports api binder c edits tr xs schedule t)
    (alt : Physical s exports api binder c edits more ys schedule u)
    (left : ExternalPC s.rip t.rip) (right : ExternalPC s.rip u.rip) :
    tr.entry = more.entry ∧ tr.clock = more.clock ∧ xs = ys ∧ t = u := by
  obtain ⟨front,_,first,run⟩ := h
  obtain ⟨other,_,second,done⟩ := alt
  have child := loaded_child e edits
  have lead := (LinkedRun.unique front other child child).1
  obtain ⟨rfl,eq⟩ := first.1.unique second.1 first.2 second.2
  exact ⟨lead,eq,Series.unique (Binding.rules loader layout) run done left.outside right.outside⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
