import Proofs.Discv5ShellReceiveMacOSX86SlotMemory

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOS.Imports
namespace Timer

variable {tr : Trace} {p : ProcessView} {rights : Clock.Rights} {req : ReceiveRequest}

theorem Execution.initial_dispatch (h : Execution s exports api c tr actions t)
    (e : Entry s exports p api rights req) (layout : ExportLayout s.rip exports)
    (last : ExternalPC s.rip t.rip) :
    let mode := waitPlan s c
    let i := firstImage mode
    let target := exports i.symbol
    let op := firstService mode
    ∃ w, BeforeImport s exports api c tr w ∧
      ∀ edits : ByteEdits, (∀ d ∈ edits, UntilSlot s d.1) →
      let start := changeBytes edits w
      ThroughClock s api c tr (beforeSlot s mode) (changeBytes edits s) start ∧
      ∀ binder pending,
      Binding.Footprint s.rip i pending (UntilSlot s) →
      Binding.SlotMemory s.rip (sp s-8) binder target i (changeBytes edits s).mem pending →
      let dest := Binding.arrival s.rip target i start pending
      let xs := Binding.route s.rip i start pending
      Binding.Transfer s.rip (continuation s) binder target i pending start xs dest ∧
        xs.length = (if pending then 6 else 1) ∧
        dest.rip = exports op.symbol ∧ dest.regs.rsp = sp s-8 ∧
        Discv5.ShellEndpoint.X86_64.continuation dest = importLink s.rip i ∧
        request op dest = firstRequest s mode ∧
        dest.mem.readSize .q (rebaseAddress s.rip i.pointerSlot) = target ∧
        ∀ abi r, Perform s.rip exports dest
          (.native op (firstRequest s mode) (sp s-8) (importLink s.rip i) abi r)
          [] (resume w abi r) := by
  obtain ⟨w,pre,run⟩ := h.load_first e layout last
  refine ⟨w,pre,?_⟩
  intro edits safe
  obtain ⟨front,dispatch⟩ := run edits safe
  refine ⟨front,?_⟩
  intro binder pending footprint initial
  have slot := initial.move (n := (changeBytes edits w).mem) footprint
    (fun _ away => pre.frame e edits away)
  have same : (changeBytes edits w).ms = w.ms ∧ (changeBytes edits w).rip = w.rip ∧
      (changeBytes edits w).regs = w.regs :=
    ByteEdits.preserve (P := fun u : Cpu => u.ms = w.ms ∧ u.rip = w.rip ∧ u.regs = w.regs)
      ⟨rfl,rfl,rfl⟩ (fun _ h _ _ => h)
  have stack : (changeBytes edits w).regs.rsp = sp s - 8 := by
    rw [same.2.2]; exact pre.2.2.2.1
  obtain ⟨state,link⟩ := slot.at_call (s := changeBytes edits w) pre.2.1 same.1 same.2.1 stack
  exact dispatch binder pending state link

end Timer

end Discv5.ShellReceive.MacOS.X86_64
