import ImportedProofs.Discv5OnPong.Persist
import ImportedProofs.Discv5OnPong.ARM64EndHost
namespace Discv5.OnPong.ARM64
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

structure RefreshArgs (l : Layout) (k : Nat) (u : State) : Prop where
  first : u.readReg64 (.gpr 0) = l.scratch.base
  second : u.readReg64 (.gpr 1) = (ask l k).node
  third : u.readReg64 (.gpr 2) = 771#64
  fourth : u.readReg64 (.gpr 3) = 1#64
  fifth : u.readReg64 (.gpr 4) = 0#64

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

theorem Handoff.send_stack (call : Handoff l code initial s u target back)
    (o : Start l i d code initial) :
    (stack u).base = (sendLayout l).sp := by
  rw [call.outer_base o,target_stack,Layout.linkBytes,o.arch]
  exact (BitVec.sub_zero _).symm

end Discv5.OnPong.ARM64
