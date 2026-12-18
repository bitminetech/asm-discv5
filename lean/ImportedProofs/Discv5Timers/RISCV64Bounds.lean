import ImportedProofs.Discv5Timers.RISCV64Handoff

noncomputable section
namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.RISCV64 (fixedRegs)
open RequestDispatch.RISCV64 (Known)
open Discv5.Bucket.RISCV64 (pushState savedGpr)

variable {p : Placement} {base : Word} {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Machine}
variable {op : Op} {j : Nat} {c : Driver p base l i b allocated code initial}

open Discv5.Bucket.RISCV64 (stack Frame)
open RequestDispatch.RISCV64 (Linear)

open Discv5.Bucket.RISCV64 (stackPointer)
variable {dest stop q : Word}

theorem Handoff.bounds (h : Handoff p base l code initial s u dest stop) (o : Start p base l i b allocated code initial) :
    (stackPointer u).toNat = l.sp.toNat + 336 ∧ (stackPointer u).toNat % 16 = 0 ∧
    (top l).toNat = (stackPointer u).toNat + 0 := by
  have loc : (stackPointer u) = top l := by rw [stackPointer,h.sp]; rfl
  have hi := o.envelope.top_nat
  have lower := o.envelope.child.top_nat
  obtain ⟨_,data⟩ := o.context
  have align := o.envelope.aligned data.space.valid
  change (top l).toNat = (LookupStart.top l).toNat + (LookupStart.own l).bytes at hi
  simp [LookupStart.own,LookupAdvance.outer,Reply.upper,Layout.linkBytes,PacketEncode.Frame.linkSize,o.arch] at hi lower
  rw [loc]
  omega

theorem Handoff.outer_base (call : Handoff p base l code initial s u dest stop)
    (o : Start p base l i b allocated code initial) :
    (stack u).base = LookupStart.top l := by
  change stackPointer u - 112#64 = _
  have loc : stackPointer u = top l := by rw [stackPointer,call.sp]; rfl
  rw [loc]
  have width : (LookupStart.own l).bytes = 112 := by unfold LookupStart.own; rw [o.arch]
  change LookupStart.top l + BitVec.ofNat 64 (LookupStart.own l).bytes - 112#64 = _
  rw [width]
  exact BitVec.add_sub_cancel _ _

theorem Handoff.outer_inside (call : Handoff p base l code initial s u dest stop)
    (o : Start p base l i b allocated code initial) (hit : (stack u).Contains q) :
    (LookupStart.own l).Contains q := by
  have loc := call.outer_base o
  have width : (LookupStart.own l).bytes = 112 := by unfold LookupStart.own; rw [o.arch]
  change (stack u).base.toNat ≤ q.toNat ∧
    q.toNat < (stack u).base.toNat + 112 at hit
  rw [loc] at hit
  change (LookupStart.top l).toNat ≤ q.toNat ∧
    q.toNat < (LookupStart.top l).toNat + (LookupStart.own l).bytes
  rw [width]
  omega

theorem Handoff.ping_base (call : Handoff p base l code initial s u dest stop)
    (o : Start p base l i b allocated code initial) :
    (stack u).base = (pingLayout l).sp := by
  change (stack u).base = LookupStart.top l - BitVec.ofNat 64 l.linkBytes
  rw [call.outer_base o]
  simp [Layout.linkBytes,PacketEncode.Frame.linkSize,o.arch]

theorem Handoff.advance_base (call : Handoff p base l code initial s u dest stop)
    (o : Start p base l i b allocated code initial) :
    (stack u).base = NodesSend.level (advanceLayout l) := by
  rw [call.outer_base o]
  change l.sp + BitVec.ofNat 64 (Reply.upper l).bytes + BitVec.ofNat 64 l.linkBytes +
    BitVec.ofNat 64 (LookupAdvance.outer l).bytes = l.sp +
    BitVec.ofNat 64 (LookupStart.own l).bytes + BitVec.ofNat 64 (Reply.upper l).bytes
  simp [LookupStart.own,LookupAdvance.outer,Layout.linkBytes,PacketEncode.Frame.linkSize,o.arch]
  ac_rfl

end Discv5.Timers.RISCV64
