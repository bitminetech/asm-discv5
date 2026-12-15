import Proofs.Discv5ShellReceiveMacOSArm64ThroughClock

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellEndpoint.ARM64 (continuation)

namespace Binding

variable {s t u : State}

theorem Arguments.refl (s : State) : Arguments s s := ⟨rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩

theorem Arguments.trans (h : Arguments s t) (k : Arguments t u) : Arguments s u :=
  ⟨k.stack.trans h.stack,k.link.trans h.link,fun op => (k.args op).trans (h.args op),
    fun abi r => (k.reply abi r).trans (h.reply abi r)⟩

theorem edited_arguments (s : State) (edits : ByteEdits) : Arguments s (changeBytes edits s) := by
  refine ByteEdits.preserve (P := Arguments s) (Arguments.refl s) ?_
  intro t prev w _
  exact prev.trans ⟨rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩

theorem dispatch_edited {base binder : Address} {exports : String → Address}
    {i : Image (BitVec 32)} {op : NativeService} {pending : Bool} {edits : ByteEdits}
    (h : SlotState base binder (exports i.symbol) i (changeBytes edits s) pending)
    (site : serviceAt i.callOffset = some op) (stop : Address) :
    let api := exports i.symbol
    let v := changeBytes edits s
    let dest := arrival base binder api i v pending
    Transfer base stop binder api i pending v (route base i v pending) dest ∧
      dest.pc = exports op.symbol ∧ Arguments s dest ∧
      dest.mem.read64 (i.pointerSlot + (base-Linked.base)) = api ∧
      ∀ abi r, Perform base exports dest
        (.native op (request op s) s.sp (continuation s) abi r) [] (resume s abi r) := by
  obtain ⟨run,pc,_,slot,args⟩ := h.enter stop
  have same := (edited_arguments s edits).trans args
  refine ⟨run,?_,same,slot,?_⟩
  · rw [h.symbol site]; exact pc
  · intro abi r
    exact same.perform (by rw [h.symbol site]; exact pc) abi r

end Binding

end Discv5.ShellReceive.MacOS.ARM64
