import Proofs.Discv5ShellReceiveMacOSX86FirstResponse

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

theorem Execution.first_reply (h : Execution s exports api c tr actions t)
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
        let writes := edits ++ Binding.bindingWrites s.rip (sp s-8) target i pending
        (∀ d ∈ writes, FirstFree s p mode d.1) →
        ∀ abi r, FirstResponse s p mode w r →
          FirstResponse s p mode dest (Binding.replyWith writes r) ∧
          Perform s.rip exports dest
            (.native op (firstRequest s mode) (sp s-8) (importLink s.rip i) abi (Binding.replyWith writes r))
            [] (changeBytes writes (resume w abi r)) := by
  obtain ⟨w,pre,run⟩ := h.initial_dispatch e layout last
  refine ⟨w,pre,?_⟩
  intro edits safe
  obtain ⟨front,dispatch⟩ := run edits safe
  refine ⟨front,?_⟩
  intro binder pending footprint initial
  obtain ⟨transfer,n,pc,stack,link,arg,pointer,reply⟩ := dispatch binder pending footprint initial
  refine ⟨transfer,n,pc,stack,link,arg,pointer,?_⟩
  dsimp only
  intro free abi r valid
  let i := firstImage (waitPlan s c)
  have mem := Binding.arrival_overlay s.rip (exports i.symbol) i w edits pending
  rw [pre.2.2.2.1] at mem
  refine ⟨valid.move free mem,?_⟩
  rw [← Binding.resume_overlay]
  exact reply _ _

end Timer

end Discv5.ShellReceive.MacOS.X86_64
