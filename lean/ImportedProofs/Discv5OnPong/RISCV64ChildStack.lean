import ImportedProofs.Discv5OnPong.Persist
import ImportedProofs.Discv5OnPong.RISCV64EndHost
noncomputable section

namespace Discv5.OnPong.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

structure EndArgs (l : Layout) (j : Nat) (u : Machine) : Prop where
  first : u.regs.get? .x10 = some l.scratch.base
  second : u.regs.get? .x11 = some (record l j).base
  third : u.regs.get? .x12 = some 1#64

structure RefreshArgs (l : Layout) (k : Nat) (u : Machine) : Prop where
  first : u.regs.get? .x10 = some l.scratch.base
  second : u.regs.get? .x11 = some (ask l k).node
  third : u.regs.get? .x12 = some 771#64
  fourth : u.regs.get? .x13 = some 1#64
  fifth : u.regs.get? .x14 = some 0#64

variable {u : Machine} {target back : Address}

theorem Handoff.outer_base (call : Handoff p base l code initial s u target back)
    (o : Start p base l i d code initial) :
    (stack u).base = LookupStart.top l := by
  change stackPointer u - 112#64 = _
  rw [stackPointer,call.sp]
  have width : (outer l).bytes = 112 := by unfold outer LookupStart.own; rw [o.arch]
  change LookupStart.top l + BitVec.ofNat 64 (outer l).bytes - 112#64 = _
  rw [width]
  exact BitVec.add_sub_cancel _ _

theorem Handoff.outer_inside (call : Handoff p base l code initial s u target back)
    (o : Start p base l i d code initial) (hit : (stack u).Contains q) :
    (outer l).Contains q := by
  have start := call.outer_base o
  have width : (outer l).bytes = 112 := by unfold outer LookupStart.own; rw [o.arch]
  change (stack u).base.toNat ≤ q.toNat ∧ q.toNat < (stack u).base.toNat + 112 at hit
  rw [start] at hit
  change (LookupStart.top l).toNat ≤ q.toNat ∧ q.toNat < (LookupStart.top l).toNat + (outer l).bytes
  rw [width]
  omega

theorem Handoff.send_stack (call : Handoff p base l code initial s u target back)
    (o : Start p base l i d code initial) :
    (stack u).base = (sendLayout l).sp := by
  rw [call.outer_base o,target_stack,Layout.linkBytes,o.arch]
  exact (BitVec.sub_zero _).symm

end Discv5.OnPong.RISCV64
