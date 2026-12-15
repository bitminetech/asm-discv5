import Proofs.Discv5ShellReceiveMacOSX86FreeLead
import Proofs.Discv5ShellReceiveMacOSX86Stage

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSend.X86_64.Linux (patch_outside)

namespace Binding


open Discv5.ShellEndpoint.X86_64 (continuation)
variable {binder : Val} {edits : ByteEdits} {pending : Bool} {i : Image UInt8}

/-- The real push and call can leave a different write history than the trimmed
overlay. Dispatch uses the machine that executed them and compares all reads. -/
theorem SlotMemory.nested_dispatch (ready : Ready base (exports i.symbol) i s)
    (initial : SlotMemory base s.regs.rsp binder (exports i.symbol) i t.mem pending)
    (site : serviceAt i.callOffset = some .releaseSet) (stop : Val)
    (live : t.ms = s.ms) (pc : t.rip = s.rip) (same : Arguments s t .releaseSet)
    (mem : SameBytes (overlay edits s.mem) t.mem) :
    let target := exports i.symbol
    let dest := arrival base target i t pending
    let trace := route base i t pending
    let writes := edits ++ bindingWrites base s.regs.rsp target i pending
    let calls := events i (s.regs.rsp-16) pending
    let logical := s.setRip target
    Run base stop binder exports t trace calls dest ∧
      Arguments s dest .releaseSet ∧ SameBytes (overlay writes s.mem) dest.mem ∧
      ∀ abi r, Run base stop binder exports t trace
        (calls ++ [.inl (.native .releaseSet (request .releaseSet logical) logical.regs.rsp
          (Discv5.ShellEndpoint.X86_64.continuation logical) abi (replyWith writes r))])
        (changeBytes writes (resume logical abi r)) := by
  obtain ⟨slot,link⟩ := initial.at_call ready live pc same.stack
  have loans (lazy : pending = true) : StackLoans base i t .releaseSet :=
    ⟨link lazy,by simp⟩
  obtain ⟨transfer,atTarget,_,_,_,args⟩ := slot.enter stop loans ready.target
  have run := Transfer.run (exports := exports) transfer ready.image
    (fun lazy => (initial.mapping lazy).lazySlot)
  rw [args.stack,same.stack] at run
  have both := same.trans args
  refine ⟨run,both,?_,?_⟩
  · have arrivalEq := arrival_overlay base (exports i.symbol) i t [] pending
    rw [same.stack] at arrivalEq
    intro a
    rw [overlay_append]
    exact (overlay_read _ (mem a)).trans (arrivalEq a)
  intro abi r
  have stub := stub_arguments (exports i.symbol) s .releaseSet
  rw [stub.args,stub.stack,stub.link,stub.reply,← resume_overlay]
  have address : (arrival base (exports i.symbol) i t pending).rip = exports Service.releaseSet.symbol := by
    rw [slot.symbol site]
    exact atTarget
  exact run.reply (both.perform address _ _)

end Binding

end Discv5.ShellReceive.MacOS.X86_64
