import ImportedProofs.Discv5OnPong.Below
import ImportedProofs.Discv5OnNodes.RISCV64Item
noncomputable section

namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

variable {u : Machine} {dest stop : Address}

theorem Handoff.bounds (h : Handoff p base l code initial s u dest stop) (o : Start p base l i d code initial) :
    (stackPointer u).toNat = l.sp.toNat + 336 ∧ (stackPointer u).toNat % 16 = 0 ∧
    (top l).toNat = (stackPointer u).toNat + 0 := by
  have loc : (stackPointer u) = top l := by rw [stackPointer,h.sp]; rfl
  have hi := o.envelope.top_nat
  have lower := o.envelope.child.top_nat
  have align := o.envelope.aligned o.before.valid
  change (top l).toNat = (LookupStart.top l).toNat + (LookupStart.own l).bytes at hi
  simp [LookupStart.own,LookupAdvance.outer,Reply.upper,Layout.linkBytes,PacketEncode.Frame.linkSize,o.arch] at hi lower
  rw [loc]
  omega

theorem Handoff.find_stack (call : Handoff p base l code initial s u dest stop)
    (o : Start p base l i d code initial) (hit : (RequestMatch.RISCV64.stack u).Contains q) :
    Below l q := by
  obtain ⟨low,_,hi⟩ := call.bounds o
  change ((stackPointer u)-112#64).toNat ≤ q.toNat ∧ q.toNat < ((stackPointer u)-112#64).toNat + 112 at hit
  rw [BitVec.toNat_sub_of_le (by change 112 ≤ (stackPointer u).toNat; omega),
    show (112#64).toNat = 112 by rfl] at hit
  unfold Below
  omega

end Discv5.OnNodes.RISCV64
