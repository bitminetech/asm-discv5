import ImportedProofs.Discv5OnPong.Below
import ImportedProofs.Discv5OnNodes.X86_64Item
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

variable {u : Cpu} {dest stop : Address}

theorem Handoff.bounds (h : Handoff l code initial s u dest stop) (o : Start l i d code initial) :
    u.regs.rsp.toNat = l.sp.toNat + 208 ∧ u.regs.rsp.toNat % 16 = 8 ∧
    (top l).toNat = u.regs.rsp.toNat + 8 := by
  have loc : u.regs.rsp = top l - 8#64 := h.sp
  have hi := o.envelope.top_nat
  have lower := o.envelope.child.top_nat
  have align := o.envelope.aligned o.before.valid
  change (top l).toNat = (LookupStart.top l).toNat + (LookupStart.own l).bytes at hi
  simp [LookupStart.own,LookupAdvance.outer,Reply.upper,Layout.linkBytes,PacketEncode.Frame.linkSize,o.arch] at hi lower
  rw [loc,BitVec.toNat_sub_of_le (by change 8 ≤ (top l).toNat; omega),show (8#64).toNat = 8 by rfl]
  omega

theorem Handoff.find_stack (call : Handoff l code initial s u dest stop)
    (o : Start l i d code initial) (hit : (RequestMatch.X86_64.stack u).Contains q) :
    Below l q ∧ q.toNat < u.regs.rsp.toNat := by
  obtain ⟨low,_,hi⟩ := call.bounds o
  change (u.regs.rsp-64#64).toNat ≤ q.toNat ∧ q.toNat < (u.regs.rsp-64#64).toNat + 64 at hit
  rw [BitVec.toNat_sub_of_le (by change 64 ≤ u.regs.rsp.toNat; omega),
    show (64#64).toNat = 64 by rfl] at hit
  unfold OnPong.Below
  omega

theorem Handoff.link (h : Handoff l code initial s u dest stop) (o : Start l i d code initial) :
    SendMessage.Within ⟨u.regs.rsp,8⟩ (outer l) := by
  rw [h.sp]
  exact o.envelope.link_inside o.arch

end Discv5.OnNodes.X86_64
