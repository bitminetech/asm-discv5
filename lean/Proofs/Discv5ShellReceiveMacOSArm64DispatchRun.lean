import Proofs.Discv5ShellReceiveMacOSArm64FirstChecked

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellEndpoint.ARM64 (continuation)

namespace Binding

variable {base stop binder : Address} {s : State} {exports : String → Address}
    {edits : ByteEdits} {pending : Bool} {i : Image (BitVec 32)} {op : NativeService}

theorem SlotMemory.dispatch
    (ready : Ready (base-Linked.base) (exports i.symbol) i s)
    (initial : SlotMemory (base-Linked.base) s.sp binder (exports i.symbol) i
      (changeBytes edits s) pending)
    (site : serviceAt i.callOffset = some op) (stop : Address) :
    let start := changeBytes edits s
    let target := exports i.symbol
    let dest := arrival base binder target i start pending
    let trace := route base i start pending
    let writes := edits ++ bindingWrites (base-Linked.base) s.sp target i pending
    let calls := events i (s.sp-16) pending
    let logical := atPlatform i exports s
    Run base stop binder exports start trace calls dest ∧
      dest.pc = exports op.symbol ∧ Arguments s dest ∧
      dest.mem = overlay writes logical.mem ∧
      dest.mem.read64 (i.pointerSlot+(base-Linked.base)) = target ∧
      ∀ abi r, Run base stop binder exports start trace
        (calls ++ [.inl (.native op (request op logical) logical.sp (continuation logical)
          abi (replyWith writes r))]) (changeBytes writes (resume logical abi r)) := by
  have same : (changeBytes edits s).status = s.status ∧ (changeBytes edits s).pc = s.pc :=
    ByteEdits.preserve (P := fun u : State => u.status = s.status ∧ u.pc = s.pc)
      ⟨rfl,rfl⟩ (fun _ prev _ _ => prev)
  have slot := initial.at_call ready same.1 same.2 (edited_arguments s edits).stack
  obtain ⟨transfer,pc,args,ptr,call⟩ := dispatch_edited (exports := exports) slot site stop
  have run := Transfer.run (exports := exports) transfer ready.image
    (fun lazy => (initial.mapping lazy).lazySlot)
  rw [args.stack] at run
  refine ⟨run,pc,args,arrival_overlay base binder _ i s edits pending ready.aligned,ptr,?_⟩
  intro abi r
  have stub : Arguments s (atPlatform i exports s) := stub_arguments _ _
  rw [stub.args,stub.stack,stub.link,stub.reply,← resume_overlay]
  exact run.reply (call _ _)

end Binding

end Discv5.ShellReceive.MacOS.ARM64
