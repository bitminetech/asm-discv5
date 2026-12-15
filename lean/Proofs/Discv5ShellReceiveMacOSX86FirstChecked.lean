import Proofs.Discv5ShellReceiveMacOSX86DispatchSeparate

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

open Discv5.ShellReceive.MacOSWait (WaitPlan)

theorem Execution.first_checked (h : Execution s exports api c tr actions t)
    (e : Entry s exports p api rights req) (layout : ExportLayout s.rip exports)
    (last : ExternalPC s.rip t.rip) {binder : Val} {edits : ByteEdits} {pending : Bool}
    (loader : ExternalPC s.rip binder)
    (load : Loading s exports binder p (waitPlan s c) edits pending) :
    let mode := waitPlan s c
    let i := firstImage mode
    let writes := firstWrites s exports mode edits pending
    let used := Binding.events i (sp s-8-16) pending
    ∃ w xs dest, BeforeImport s exports api c tr w ∧
      xs = firstPath s mode pending ∧ xs.length ≤ (if pending then 20 else 15) ∧ dest.rip = exports (firstService mode).symbol ∧
      request (firstService mode) dest = firstRequest s mode ∧
      Physical s exports api binder c edits tr xs used dest ∧
      (∀ more ys u, Physical s exports api binder c edits more ys used u →
        ExternalPC s.rip u.rip → tr.entry = more.entry ∧ tr.clock = more.clock ∧
          xs = ys ∧ dest = u) ∧
      (∀ a, DispatchApart s a → ∀ b,
        Physical s exports api binder c (edits ++ [(a,b)]) tr xs used (patch dest a b) ∧
        ∀ n, n ≤ tr.entry.length + tr.clock.length + xs.length →
          ∃ mid, PhysicalCut binder xs s exports api c tr (changeBytes edits s) n mid ∧
            PhysicalCut binder xs s exports api c tr (patch (changeBytes edits s) a b) n (patch mid a b)) ∧
      ∀ abi r, FirstResponse s p mode w r →
        FirstResponse s p mode dest (Binding.replyWith writes r) ∧
        Physical s exports api binder c edits tr xs
          (used ++ [.inl (.native (firstService mode) (firstRequest s mode) (sp s-8)
            (importLink s.rip i) abi (Binding.replyWith writes r))])
          (changeBytes writes (resume w abi r)) := by
  obtain ⟨w,xs,dest,pre,rfl,n,pc,arg,run,response⟩ := h.begin_physical e layout last load
  refine ⟨w,_,dest,pre,rfl,n,pc,arg,run,?_,?_,response⟩
  · intro more ys u other ext
    exact run.unique e.start.entry loader layout other (by rw [pc]; exact layout (firstService (waitPlan s c))) ext
  intro a away b
  have safe := h.first_separate e.start.entry away pending
  have clock := fun d m => (load.safe d m).clock
  refine ⟨?_,run.prefix_peer e.start.entry e.start.clock clock safe b⟩
  have peer := run.peer e.start.entry e.start.clock clock safe b
  cases pending <;> exact peer

end Timer

end Discv5.ShellReceive.MacOS.X86_64
