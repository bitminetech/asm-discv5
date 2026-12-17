import ImportedProofs.Discv5LookupStart.Under
import ImportedProofs.Discv5LookupStart.RISCV64Recover
noncomputable section

namespace Discv5.LookupStart.RISCV64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {u : Machine} {dest stop : Address}

theorem Handoff.bounds (h : Handoff p l code s u dest stop) (o : Start p base l i book d code initial) :
    (CandidateInsert.RISCV64.stackPointer u).toNat = l.sp.toNat + 224 ∧ (CandidateInsert.RISCV64.stackPointer u).toNat % 16 = 0 ∧
    (top l).toNat = (CandidateInsert.RISCV64.stackPointer u).toNat + 0 := by
  have loc : (CandidateInsert.RISCV64.stackPointer u) = top l := by rw [CandidateInsert.RISCV64.stackPointer,h.sp]; rfl
  have hi := o.envelope.top_nat
  have low := o.space.valid.stackAlign
  unfold upper LookupAdvance.outer Layout.linkBytes at hi
  unfold Layout.linkBytes at low
  rw [o.arch] at hi low
  change l.sp.toNat % 16 = 0 at low
  change (top l).toNat = l.sp.toNat + 112 + 0 + 112 at hi
  rw [loc]
  omega

theorem Handoff.insert_stack (h : Handoff p l code s u dest stop) (o : Start p base l i book d code initial)
    (hit : (CandidateInsert.RISCV64.callerStack u).Contains q ∨ (CandidateInsert.RISCV64.childStack u).Contains q) :
    Below l q := by
  obtain ⟨low,_,hi⟩ := h.bounds o
  rcases hit with hit | hit
  · change ((CandidateInsert.RISCV64.stackPointer u)-112#64).toNat ≤ q.toNat ∧ q.toNat < ((CandidateInsert.RISCV64.stackPointer u)-112#64).toNat + 112 at hit
    rw [BitVec.toNat_sub_of_le (by change 112 ≤ (CandidateInsert.RISCV64.stackPointer u).toNat; omega),show (112#64).toNat = 112 by rfl] at hit
    unfold Below
    omega
  change ((CandidateInsert.RISCV64.stackPointer u)-224#64).toNat ≤ q.toNat ∧ q.toNat < ((CandidateInsert.RISCV64.stackPointer u)-224#64).toNat + 112 at hit
  rw [BitVec.toNat_sub_of_le (by change 224 ≤ (CandidateInsert.RISCV64.stackPointer u).toNat; omega),show (224#64).toNat = 224 by rfl] at hit
  unfold Below
  omega

end Discv5.LookupStart.RISCV64
