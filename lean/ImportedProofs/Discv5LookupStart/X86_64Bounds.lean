import ImportedProofs.Discv5LookupStart.Under
import ImportedProofs.Discv5LookupStart.X86_64Recover
namespace Discv5.LookupStart.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {u : Cpu} {dest stop : Address}

theorem Handoff.bounds (h : Handoff l code s u dest stop) (o : Start l i book d code initial) :
    u.regs.rsp.toNat = l.sp.toNat + 144 ∧ u.regs.rsp.toNat % 16 = 8 ∧
    (top l).toNat = u.regs.rsp.toNat + 8 := by
  have loc : u.regs.rsp = top l - 8#64 := h.sp
  have hi := o.envelope.top_nat
  have low := o.space.valid.stackAlign
  unfold upper LookupAdvance.outer Layout.linkBytes at hi
  unfold Layout.linkBytes at low
  rw [o.arch] at hi low
  change l.sp.toNat % 16 = 8 at low
  change (top l).toNat = l.sp.toNat + 64 + 8 + 80 at hi
  rw [loc,BitVec.toNat_sub_of_le (by change 8 ≤ (top l).toNat; omega),show (8#64).toNat = 8 by rfl]
  omega

theorem Handoff.direction (h : Handoff l code s u dest stop) (o : Start l i book d code initial)
    (parent : Pinned l code initial q s) : u.flags.df = false := by
  have eq := h.fixed.trans parent.fixed
  simp only [fixedRegs,Crypto.X86_64.platformState,Prod.mk.injEq] at eq
  exact eq.2.2.2.2.2.trans o.direction

theorem Handoff.link (h : Handoff l code s u dest stop) (o : Start l i book d code initial) :
    SendMessage.Within ⟨u.regs.rsp,8⟩ (LookupAdvance.outer l) := by
  rw [h.sp]
  exact o.envelope.link_inside o.arch

theorem Handoff.insert_stack (h : Handoff l code s u dest stop) (o : Start l i book d code initial)
    (hit : (CandidateInsert.X86_64.stack u).Contains q) :
    Below l q ∧ q.toNat < u.regs.rsp.toNat := by
  obtain ⟨low,_,hi⟩ := h.bounds o
  change (u.regs.rsp-128#64).toNat ≤ q.toNat ∧ q.toNat < (u.regs.rsp-128#64).toNat + 128 at hit
  rw [BitVec.toNat_sub_of_le (by change 128 ≤ u.regs.rsp.toNat; omega),show (128#64).toNat = 128 by rfl] at hit
  unfold Below
  omega

end Discv5.LookupStart.X86_64
