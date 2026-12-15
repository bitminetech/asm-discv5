import Proofs.Discv5ShellReceiveMacOSX86DispatchRun

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports
open Discv5.Bucket.X86_64 (writeN_outside)

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {process : ProcessView} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return}
    {binder : Val} {edits : ByteEdits} {pending : Bool}

structure SiteLoaded (s u : Cpu) (exports : String → Val) (site : Site pc op)
    (binder : Val) (edits : ByteEdits) (pending : Bool) : Prop where
  code : ∀ w ∈ edits, Binding.CodeApart w.1 (s.rip+BitVec.ofNat 64 pc) 5
  stack : ∀ w ∈ edits, Binding.StackApart (sp s-8) op w.1
  seventh : pending = true → Binding.Seventh s.rip (sp s-8) site.image op
  keep : Binding.Footprint s.rip site.image pending (WordApart (sp s-8))
  slot : Binding.SlotMemory s.rip (sp s-8) binder (exports site.image.symbol)
    site.image (changeBytes edits u).mem pending

theorem Invocation.physical (h : Invocation s exports site u arg abi r xs v) (atSite : At s exports u pc)
    (layout : Layout s process) (load : SiteLoaded s u exports site binder edits pending) :
    let i := site.image
    let target := exports i.symbol
    let stub := changeBytes edits (beforeService i u)
    let dest := Binding.arrival s.rip target i stub pending
    let trace := observe u (importedCall i) :: Binding.route s.rip i stub pending
    let calls := Binding.events i (sp s-8-16) pending
    let writes := edits ++ Binding.bindingWrites s.rip (sp s-8) target i pending
    Binding.Run s.rip (continuation s) binder exports (changeBytes edits u) trace calls dest ∧
      dest.rip = exports op.symbol ∧ request op dest = arg ∧
      Binding.SameBytes (Binding.overlay writes (pushed s pc u.mem)) dest.mem ∧
      Binding.Run s.rip (continuation s) binder exports (changeBytes edits u) trace
        (calls ++ [.inl (.native op arg (sp s-8) (s.rip+BitVec.ofNat 64 (pc+5)) abi
          (Binding.replyWith writes r))]) (changeBytes writes v) := by
  let w := beforeService site.image u
  have ready := invocation_ready site.member (atSite.loans layout site)
  have pos : w.regs.rsp = sp s-8 := h.call.stack
  have mem : w.mem = pushed s pc u.mem := h.call.memory
  have slot : Binding.SlotMemory s.rip w.regs.rsp binder (exports site.image.symbol)
      site.image (changeBytes edits w).mem pending := by
    rw [pos]
    refine load.slot.move load.keep (fun a free => changed_read edits ?_)
    rw [mem]
    exact writeN_outside _ _ _ _ _ free
  have lead := LinkedRun.changes h.call.steps.1.block (edits := edits) (by
    intro d m o ho
    rw [List.mem_singleton] at ho
    rw [ho,invocation_access,if_neg site.normal,h.call.start,atSite.stack]
    exact independent_write (load.code d m) (load.stack d m).1)
  have name : serviceAt site.image.callOffset = some op := by rw [site.offsetPC,site.service]
  obtain ⟨run,atTarget,args,memory,_,reply⟩ :=
    Binding.SlotMemory.dispatch (exports := exports) ready slot name (continuation s)
      (by rw [pos]; exact load.seventh) (by rw [pos]; exact load.stack)
  have argEq : request op w = arg :=
    (Binding.stub_arguments (exports site.image.symbol) w op).args.symm.trans h.call.arguments
  have path := Series.prepend lead run
  have done := Series.prepend lead (reply abi r)
  rw [pos] at path memory done
  have argAt := h.call.arguments
  have stackAt := h.call.stack
  have memAt := h.call.memory
  have linkAt := h.call.value
  unfold serviceState at argAt stackAt memAt linkAt
  rw [memAt] at memory
  rw [argAt,stackAt,Discv5.ShellEndpoint.X86_64.continuation,linkAt] at done
  rw [h.finish]
  exact ⟨path,atTarget,args.args.trans argEq,memory,done⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
