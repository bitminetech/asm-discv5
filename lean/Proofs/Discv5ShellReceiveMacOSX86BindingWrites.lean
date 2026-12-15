import Proofs.Discv5ShellReceiveMacOSX86Overlay

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Binding

def bindingWrites (base stack api : Val) (i : Image UInt8) (pending : Bool) :
    ByteEdits :=
  if pending then
    stores (stack-8) (BitVec.ofNat 64 i.bindIndex) 8 ++
    stores (stack-16) (rebaseAddress base intelCookie) 8 ++
    stores (rebaseAddress base i.pointerSlot) api 8
  else []

theorem arrival_overlay (base api : Val) (i : Image UInt8) (s : Cpu)
    (edits : ByteEdits) (pending : Bool) :
    let writes := edits ++ bindingWrites base s.regs.rsp api i pending
    SameBytes (overlay writes s.mem) (arrival base api i (changeBytes edits s) pending).mem := by
  have h : SameBytes (overlay edits s.mem) (changeBytes edits s).mem := by
    rw [edited_memory]
    exact fun _ => rfl
  cases pending with
  | false =>
    simp only [bindingWrites,Bool.false_eq_true,if_false,List.append_nil]
    exact h
  | true =>
    have stack : (changeBytes edits s).regs.rsp = s.regs.rsp :=
      ByteEdits.preserve (P := fun u : Cpu => u.regs.rsp = s.regs.rsp) rfl (fun _ eq _ _ => eq)
    simp only [arrival,bindingWrites,if_true,boundState,resolveSlot,lazyStack,stack,overlay_append]
    apply SameBytes.stored
    apply SameBytes.stored
    exact h.stored _ _ _

end Binding

end Discv5.ShellReceive.MacOS.X86_64
