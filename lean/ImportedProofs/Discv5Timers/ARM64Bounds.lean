import ImportedProofs.Discv5Timers.ARM64Handoff

noncomputable section
namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)


set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : State}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

open Discv5.Bucket.ARM64 (stack savedBytes saved_length setupTrace)

variable {dest stop q : Word}

theorem Handoff.bounds (h : Handoff l code initial s u dest stop) (o : Start l i b allocated code initial) :
    u.sp.toNat = l.sp.toNat + 288 ∧ u.sp.toNat % 16 = 0 ∧
    (top l).toNat = u.sp.toNat + 0 := by
  have loc : u.sp = top l := h.sp
  have hi := o.envelope.top_nat
  have lower := o.envelope.child.top_nat
  obtain ⟨_,data⟩ := o.context
  have align := o.envelope.aligned data.space.valid
  change (top l).toNat = (LookupStart.top l).toNat + (LookupStart.own l).bytes at hi
  simp [LookupStart.own,LookupAdvance.outer,Reply.upper,Layout.linkBytes,PacketEncode.Frame.linkSize,o.arch] at hi lower
  rw [loc]
  omega

theorem Handoff.outer_base (call : Handoff l code initial s u dest stop)
    (o : Start l i b allocated code initial) :
    (stack u).base = LookupStart.top l := by
  change u.sp - 96#64 = _
  rw [call.sp]
  have width : (LookupStart.own l).bytes = 96 := by unfold LookupStart.own; rw [o.arch]
  change LookupStart.top l + BitVec.ofNat 64 (LookupStart.own l).bytes - 96#64 = _
  rw [width]
  exact BitVec.add_sub_cancel _ _

theorem Handoff.outer_inside (call : Handoff l code initial s u dest stop)
    (o : Start l i b allocated code initial) (hit : (stack u).Contains q) :
    (LookupStart.own l).Contains q := by
  have loc := call.outer_base o
  have width : (LookupStart.own l).bytes = 96 := by unfold LookupStart.own; rw [o.arch]
  change (stack u).base.toNat ≤ q.toNat ∧
    q.toNat < (stack u).base.toNat + 96 at hit
  rw [loc] at hit
  change (LookupStart.top l).toNat ≤ q.toNat ∧
    q.toNat < (LookupStart.top l).toNat + (LookupStart.own l).bytes
  rw [width]
  omega

theorem Handoff.ping_base (call : Handoff l code initial s u dest stop)
    (o : Start l i b allocated code initial) :
    (stack u).base = (pingLayout l).sp := by
  change (stack u).base = LookupStart.top l - BitVec.ofNat 64 l.linkBytes
  rw [call.outer_base o]
  simp [Layout.linkBytes,PacketEncode.Frame.linkSize,o.arch]

theorem Handoff.advance_base (call : Handoff l code initial s u dest stop)
    (o : Start l i b allocated code initial) :
    (stack u).base = NodesSend.level (advanceLayout l) := by
  rw [call.outer_base o]
  change l.sp + BitVec.ofNat 64 (Reply.upper l).bytes + BitVec.ofNat 64 l.linkBytes +
    BitVec.ofNat 64 (LookupAdvance.outer l).bytes = l.sp +
    BitVec.ofNat 64 (LookupStart.own l).bytes + BitVec.ofNat 64 (Reply.upper l).bytes
  simp [LookupStart.own,LookupAdvance.outer,Layout.linkBytes,PacketEncode.Frame.linkSize,o.arch]
  ac_rfl

end Discv5.Timers.ARM64
