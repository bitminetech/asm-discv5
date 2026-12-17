import ImportedProofs.Discv5LookupStart.Under
import ImportedProofs.Discv5RequestEnd.RISCV64Recover
noncomputable section

namespace Discv5.RequestEnd.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {u : Machine} {dest stop : Address}

theorem Handoff.bounds (h : Handoff p l code s u dest stop) (o : Start p base l i book d code initial) :
    (stackPointer u).toNat = l.sp.toNat + 224 ∧ (stackPointer u).toNat % 16 = 0 ∧
    (top l).toNat = (stackPointer u).toNat + 0 := by
  have loc : (stackPointer u) = top l := by rw [stackPointer,h.sp]; rfl
  have hi := o.envelope.top_nat
  have low := o.space.valid.stackAlign
  unfold upper LookupAdvance.outer Layout.linkBytes at hi
  unfold Layout.linkBytes at low
  rw [o.arch] at hi low
  change l.sp.toNat % 16 = 0 at low
  change (top l).toNat = l.sp.toNat + 112 + 0 + 112 at hi
  rw [loc]
  omega

end Discv5.RequestEnd.RISCV64
