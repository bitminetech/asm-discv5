import Proofs.Discv5ShellReceiveMacOSX86PhysicalBound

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

def firstPath (s : Cpu) (mode : WaitPlan) (pending : Bool) :=
  let i := firstImage mode
  beforeSlot s mode ++ if pending then Binding.firstTrace s.rip (sp s-8) i
    else [Binding.trampolineTrace s.rip i]

def firstWrites (s : Cpu) (exports : String → Val) (mode : WaitPlan)
    (edits : ByteEdits) (pending : Bool) :=
  let i := firstImage mode
  edits ++ Binding.bindingWrites s.rip (sp s-8) (exports i.symbol) i pending

structure Loading (s : Cpu) (exports : String → Val) (binder : Val) (p : ProcessView)
    (mode : WaitPlan) (edits : ByteEdits) (pending : Bool) : Prop where
  safe : ∀ d ∈ edits, UntilSlot s d.1
  keep : Binding.Footprint s.rip (firstImage mode) pending (UntilSlot s)
  memory : Binding.SlotMemory s.rip (sp s-8) binder (exports (firstImage mode).symbol)
    (firstImage mode) (changeBytes edits s).mem pending
  free : ∀ d ∈ firstWrites s exports mode edits pending, FirstFree s p mode d.1

theorem before_length (s : Cpu) (mode : WaitPlan) :
    (beforeSlot s mode).length + 1 = (firstTrace s mode).length := by
  cases mode <;> simp only [beforeSlot,firstTrace,toPoll,pollTrace,toDisable,timerTrace,
    callTrace,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem Execution.begin_physical (h : Execution s exports api c tr actions t)
    (e : Entry s exports p api rights req) (layout : ExportLayout s.rip exports)
    (last : ExternalPC s.rip t.rip) {binder : Val} {edits : ByteEdits} {pending : Bool}
    (load : Loading s exports binder p (waitPlan s c) edits pending) :
    let mode := waitPlan s c
    let i := firstImage mode
    let writes := firstWrites s exports mode edits pending
    let used := Binding.events i (sp s-8-16) pending
    ∃ w xs dest, BeforeImport s exports api c tr w ∧
      xs = firstPath s mode pending ∧ xs.length ≤ (if pending then 20 else 15) ∧ dest.rip = exports (firstService mode).symbol ∧
      request (firstService mode) dest = firstRequest s mode ∧
      Physical s exports api binder c edits tr xs used dest ∧
      ∀ abi r, FirstResponse s p mode w r →
        FirstResponse s p mode dest (Binding.replyWith writes r) ∧
        Physical s exports api binder c edits tr xs
          (used ++ [.inl (.native (firstService mode) (firstRequest s mode) (sp s-8)
            (importLink s.rip i) abi (Binding.replyWith writes r))])
          (changeBytes writes (resume w abi r)) := by
  obtain ⟨w,pre,beginRun⟩ := h.first_reply e layout last
  obtain ⟨front,dispatch⟩ := beginRun edits load.safe
  obtain ⟨transfer,n,pc,stack,_,arg,_,response⟩ := dispatch binder pending load.keep load.memory
  have run := front.physical h load.safe e.start.entry
    (Binding.Transfer.run (exports := exports) transfer pre.2.1.image
      (fun lazy => (load.memory.mapping lazy).lazySlot))
  rw [stack] at run
  have pos : (changeBytes edits w).regs.rsp = sp s-8 :=
    ByteEdits.preserve (put := patch) (P := fun u : Cpu => u.regs.rsp = sp s-8)
      pre.2.2.2.1 (fun _ eq _ _ => eq)
  refine ⟨w,_,_,pre,?_,?_,pc,arg,run,?_⟩
  · simp only [firstPath,Binding.route,pos]
  · rw [List.length_append,n]
    have k := before_length s (waitPlan s c)
    have bound := first_length s (waitPlan s c)
    split <;> omega
  intro abi r valid
  obtain ⟨respect,call⟩ := response load.free abi r valid
  exact ⟨respect,run.reply call⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
