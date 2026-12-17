import ImportedProofs.Discv5LookupStart.ARM64Queue
namespace Discv5.LookupStart.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {u : State} {dest stop : Address}

theorem Handoff.done_stack (call : Handoff l code s u dest stop) (o : Start l i book d code initial)
    (hit : EmitDone.ARM64.LocalWrite u q) : Below l q ∧ q.toNat < u.sp.toNat := by
  obtain ⟨low,_,high⟩ := call.bounds o
  rcases hit with hit|hit
  ·
    change (u.sp-96#64).toNat ≤ q.toNat ∧ q.toNat < (u.sp-96#64).toNat + 96 at hit
    rw [BitVec.toNat_sub_of_le (by change 96 ≤ u.sp.toNat; omega),show (96#64).toNat = 96 by rfl] at hit
    unfold Below
    omega
  ·
    change (u.sp-192#64).toNat ≤ q.toNat ∧ q.toNat < (u.sp-192#64).toNat + 96 at hit
    rw [BitVec.toNat_sub_of_le (by change 192 ≤ u.sp.toNat; omega),show (192#64).toNat = 192 by rfl] at hit
    unfold Below
    omega

theorem Handoff.nested (call : Handoff l code s u dest stop) (o : Start l i book d code initial)
    (hit : EmitDone.ARM64.LocalWrite u q) : Below l q := (call.done_stack o hit).1

theorem QueueData.targetArea (f : QueueData l i initial u) :
    EmitDone.ARM64.input u = ⟨(source initial),32⟩ :=
  congrArg (fun z => (⟨z,32⟩ : Region)) f.target

theorem QueueData.fieldArea (f : QueueData l i initial u) :
    Action.ARM64.scratchLoan u = ⟨l.scratch.base+16,8⟩ :=
  congrArg (fun z => (⟨z,8⟩ : Region)) f.field

end Discv5.LookupStart.ARM64
