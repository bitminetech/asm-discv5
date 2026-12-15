import Proofs.Discv5ShellReceiveMacOSX86BeforeImport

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

/-- At the first service on each wait path the seventh argument is unused.
The loader must still preserve the entire on-stack return word. -/
theorem Execution.load_first (h : Execution s exports api c tr actions t)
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
      ∀ binder pending, Binding.SlotState s.rip binder target i start pending →
      (pending = true → ∀ j < 8, Binding.Outside s.rip i start (start.regs.rsp + BitVec.ofNat 64 j)) →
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
  obtain ⟨w,pre⟩ := h.before_import e layout last
  refine ⟨w,pre,?_⟩
  obtain ⟨start,ready,arg,stack,link⟩ := pre
  intro edits safe
  have site := first_site (waitPlan s c)
  refine ⟨Execution.edited e.start.entry e.start.clock h start edits
    (fun d m => (safe d m).toBeforeWait) (fun d m => first_safe (safe d m) _),?_⟩
  intro binder pending slot disjoint
  have memory : ∀ d ∈ edits, Binding.StackApart w.regs.rsp (firstService (waitPlan s c)) d.1 := by
    intro d m
    rw [stack]
    exact ⟨(safe d m).linkWord,fun eq => (site.2.2 eq).elim⟩
  obtain ⟨run,pc,same,value,call⟩ :=
    Binding.dispatch_edited (exports := exports) slot site.1 (continuation s)
      (fun eq => ⟨disjoint eq,fun a => (site.2.2 a).elim⟩) ready.target memory
  refine ⟨run,Binding.route_length _ _ _ _,pc,same.stack.trans stack,same.link.trans link,
    same.args.trans arg,value,?_⟩
  intro abi r
  have reply := call abi r
  rw [arg,stack,link] at reply
  exact reply

end Timer

end Discv5.ShellReceive.MacOS.X86_64
