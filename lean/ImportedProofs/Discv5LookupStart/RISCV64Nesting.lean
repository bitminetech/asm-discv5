import ImportedProofs.Discv5LookupStart.RISCV64Queue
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

theorem Handoff.done_stack (call : Handoff p l code s u dest stop) (o : Start p base l i book d code initial)
    (hit : EmitDone.RISCV64.PrivateStack u q) : Below l q ∧ q.toNat < (stackPointer u).toNat := by
  obtain ⟨low,_,high⟩ := call.bounds o
  change (stackPointer u).toNat = l.sp.toNat + 224 at low
  change (top l).toNat = (stackPointer u).toNat + 0 at high
  rcases hit with hit|hit
  ·
    change ((stackPointer u)-112#64).toNat ≤ q.toNat ∧ q.toNat < ((stackPointer u)-112#64).toNat + 112 at hit
    rw [BitVec.toNat_sub_of_le (by change 112 ≤ (stackPointer u).toNat; omega),show (112#64).toNat = 112 by rfl] at hit
    unfold Below
    omega
  ·
    have eq : EmitDone.RISCV64.nestedStack u = ⟨stackPointer u-224#64,112⟩ := by
      unfold EmitDone.RISCV64.nestedStack EmitDone.RISCV64.stack
      simp only [BitVec.sub_sub]
      rfl
    rw [eq] at hit
    change ((stackPointer u)-224#64).toNat ≤ q.toNat ∧ q.toNat < ((stackPointer u)-224#64).toNat + 112 at hit
    rw [BitVec.toNat_sub_of_le (by change 224 ≤ (stackPointer u).toNat; omega),show (224#64).toNat = 224 by rfl] at hit
    unfold Below
    omega

theorem Handoff.nested (call : Handoff p l code s u dest stop) (o : Start p base l i book d code initial)
    (hit : EmitDone.RISCV64.PrivateStack u q) : Below l q := (call.done_stack o hit).1

theorem QueueData.targetArea (f : QueueData p l i initial u) :
    EmitDone.RISCV64.targetRegion u = ⟨(source initial),32⟩ :=
  congrArg (fun z => (⟨z,32⟩ : Region)) f.target

theorem QueueData.fieldArea (f : QueueData p l i initial u) :
    Action.RISCV64.scratchLoan u = ⟨l.scratch.base+16,8⟩ :=
  congrArg (fun z => (⟨z,8⟩ : Region)) f.field

end Discv5.LookupStart.RISCV64
