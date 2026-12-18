import ImportedProofs.Discv5Timers.X86_64Handoff

noncomputable section
namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.X86_64 (fixedRegs)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Cpu}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

variable {auth : MsgFinish.X86_64.Authority}



variable {dest stop q : Word}

theorem Handoff.bounds (h : Handoff l code initial s u dest stop) (o : Start l i b allocated code initial) :
    u.regs.rsp.toNat = l.sp.toNat + 208 ∧ u.regs.rsp.toNat % 16 = 8 ∧
    (top l).toNat = u.regs.rsp.toNat + 8 := by
  have loc : u.regs.rsp = top l - 8#64 := h.sp
  have hi := o.envelope.top_nat
  have lower := o.envelope.child.top_nat
  obtain ⟨_,data⟩ := o.context
  have align := o.envelope.aligned data.space.valid
  change (top l).toNat = (LookupStart.top l).toNat + (LookupStart.own l).bytes at hi
  simp [LookupStart.own,LookupAdvance.outer,Reply.upper,Layout.linkBytes,PacketEncode.Frame.linkSize,o.arch] at hi lower
  rw [loc,BitVec.toNat_sub_of_le (by change 8 ≤ (top l).toNat; omega),show (8#64).toNat = 8 by rfl]
  omega

theorem Handoff.outer_base (call : Handoff l code initial s u dest stop)
    (o : Start l i b allocated code initial) :
    (RequestEnd.X86_64.stack u).base = LookupStart.top l := by
  change u.regs.rsp - 56#64 = _
  rw [call.sp,BitVec.sub_sub]
  have width : (LookupStart.own l).bytes = 64 := by unfold LookupStart.own; rw [o.arch]
  change LookupStart.top l + BitVec.ofNat 64 (LookupStart.own l).bytes - 64#64 = _
  rw [width]
  exact BitVec.add_sub_cancel _ _

theorem Handoff.outer_inside (call : Handoff l code initial s u dest stop)
    (o : Start l i b allocated code initial) (hit : (RequestEnd.X86_64.stack u).Contains q) :
    (LookupStart.own l).Contains q := by
  have loc := call.outer_base o
  have width : (LookupStart.own l).bytes = 64 := by unfold LookupStart.own; rw [o.arch]
  change (RequestEnd.X86_64.stack u).base.toNat ≤ q.toNat ∧
    q.toNat < (RequestEnd.X86_64.stack u).base.toNat + 56 at hit
  rw [loc] at hit
  change (LookupStart.top l).toNat ≤ q.toNat ∧
    q.toNat < (LookupStart.top l).toNat + (LookupStart.own l).bytes
  rw [width]
  omega

theorem Handoff.ping_base (call : Handoff l code initial s u dest stop)
    (o : Start l i b allocated code initial) :
    (RequestStart.X86_64.stack u).base - 8#64 = (pingLayout l).sp := by
  change (RequestEnd.X86_64.stack u).base - 8#64 = LookupStart.top l - BitVec.ofNat 64 l.linkBytes
  rw [call.outer_base o]
  simp [Layout.linkBytes,PacketEncode.Frame.linkSize,o.arch]

theorem Handoff.advance_base (call : Handoff l code initial s u dest stop)
    (o : Start l i b allocated code initial) :
    (LookupAdvance.X86_64.stack u).base - 8#64 = NodesSend.level (advanceLayout l) := by
  change u.regs.rsp - 72#64 - 8#64 = _
  rw [call.sp,← advance_top,BitVec.sub_sub,BitVec.sub_sub]
  change NodesSend.level (advanceLayout l) + BitVec.ofNat 64 l.linkBytes +
    BitVec.ofNat 64 (LookupAdvance.outer l).bytes - 88#64 = _
  have link : l.linkBytes = 8 := by simp [Layout.linkBytes,PacketEncode.Frame.linkSize,o.arch]
  have size : (LookupAdvance.outer l).bytes = 80 := by unfold LookupAdvance.outer; rw [o.arch]
  rw [link,size,BitVec.add_assoc]
  exact BitVec.add_sub_cancel _ _

theorem Handoff.advance_inside (call : Handoff l code initial s u dest stop)
    (o : Start l i b allocated code initial) (hit : (LookupAdvance.X86_64.stack u).Contains q) :
    (LookupAdvance.outer (advanceLayout l)).Contains q := by
  have eq : (LookupAdvance.outer (advanceLayout l)).base =
      (LookupAdvance.X86_64.stack u).base := by
    change NodesSend.level (advanceLayout l) + BitVec.ofNat 64 l.linkBytes = _
    rw [← call.advance_base o,show l.linkBytes = 8 by
      simp [Layout.linkBytes,PacketEncode.Frame.linkSize,o.arch]]
    exact BitVec.sub_add_cancel _ _
  have size : (LookupAdvance.outer (advanceLayout l)).bytes = 80 := by
    change (LookupAdvance.outer l).bytes = 80
    unfold LookupAdvance.outer
    rw [o.arch]
  unfold Crypto.Baseline.Region.Contains
  rw [eq,size]
  exact ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by decide : 72 ≤ 80) _)⟩

end Discv5.Timers.X86_64
