import ImportedProofs.Discv5OnPong.ARM64EndHost
import ImportedProofs.Discv5OnNodes.Closing
import ImportedProofs.Discv5OnNodes.ARM64Next
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

structure EndArgs (l : Layout) (j : Nat) (u : State) : Prop where
  first : u.readReg64 (.gpr 0) = l.scratch.base
  second : u.readReg64 (.gpr 1) = (record l j).base
  third : u.readReg64 (.gpr 2) = 1#64

variable {u : State} {target back : Address}

theorem Handoff.outer_base (call : Handoff l code initial s u target back)
    (o : Start l i d code initial) :
    (stack u).base = LookupStart.top l := by
  change u.sp - 96#64 = _
  rw [call.sp]
  have width : (outer l).bytes = 96 := by unfold outer LookupStart.own; rw [o.arch]
  change LookupStart.top l + BitVec.ofNat 64 (outer l).bytes - 96#64 = _
  rw [width]
  exact BitVec.add_sub_cancel _ _

theorem Handoff.outer_inside (call : Handoff l code initial s u target back)
    (o : Start l i d code initial) (hit : (stack u).Contains q) :
    (outer l).Contains q := by
  have start := call.outer_base o
  have width : (outer l).bytes = 96 := by unfold outer LookupStart.own; rw [o.arch]
  change (stack u).base.toNat ≤ q.toNat ∧ q.toNat < (stack u).base.toNat + 96 at hit
  rw [start] at hit
  change (LookupStart.top l).toNat ≤ q.toNat ∧ q.toNat < (LookupStart.top l).toNat + (outer l).bytes
  rw [width]
  omega

end Discv5.OnNodes.ARM64
