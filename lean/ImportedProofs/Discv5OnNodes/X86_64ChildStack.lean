import ImportedProofs.Discv5OnPong.X86_64EndHost
import ImportedProofs.Discv5OnNodes.Closing
import ImportedProofs.Discv5OnNodes.X86_64Next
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

open Bucket.X86_64 (read_write_word)

structure EndArgs (l : Layout) (j : Nat) (u : Cpu) : Prop where
  first : u.regs.rdi = l.scratch.base
  second : u.regs.rsi = (record l j).base
  third : u.regs.rdx = 1#64

variable {u : Cpu} {target back : Address}

theorem Handoff.outer_base (call : Handoff l code initial s u target back)
    (o : Start l i d code initial) :
    (RequestEnd.X86_64.stack u).base = LookupStart.top l := by
  change u.regs.rsp - 56#64 = _
  rw [call.sp,BitVec.sub_sub]
  have width : (outer l).bytes = 64 := by unfold outer LookupStart.own; rw [o.arch]
  change LookupStart.top l + BitVec.ofNat 64 (outer l).bytes - 64#64 = _
  rw [width]
  exact BitVec.add_sub_cancel _ _

theorem Handoff.outer_inside (call : Handoff l code initial s u target back)
    (o : Start l i d code initial) (hit : (RequestEnd.X86_64.stack u).Contains q) :
    (outer l).Contains q := by
  have start := call.outer_base o
  have width : (outer l).bytes = 64 := by unfold outer LookupStart.own; rw [o.arch]
  change (RequestEnd.X86_64.stack u).base.toNat ≤ q.toNat ∧ q.toNat < (RequestEnd.X86_64.stack u).base.toNat + 56 at hit
  rw [start] at hit
  change (LookupStart.top l).toNat ≤ q.toNat ∧ q.toNat < (LookupStart.top l).toNat + (outer l).bytes
  rw [width]
  omega

end Discv5.OnNodes.X86_64
