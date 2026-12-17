import ImportedProofs.Discv5LookupStart.Material
import Proofs.Discv5LookupStartARM64FullExit
import Equal.Discv5LookupAdvanceARM64
import Equal.Discv5CandidateInsertARM64
import Proofs.Discv5CandidateInsertARM64Identifier
import Proofs.Discv5CopyARM64Memory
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

theorem copy_range (m : Memory) (b : Address) (n : Nat) :
    Copy.ARM64.readBytes m b n =
      (List.range n).map (fun j => m.read8 (b+BitVec.ofNat 64 j)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Copy.ARM64.readBytes_append,ih,List.range_succ,List.map_append]
    rfl

theorem id_read : CandidateInsert.ARM64.identifier s.mem q = value s.mem q := by
  symm
  apply unique_id
  intro j hj
  rw [LookupAdvance.targetByte,Nat.mul_comm]
  exact (CandidateInsert.ARM64.identifier_byte s.mem q ⟨j,hj⟩).symm

theorem node_read : CandidateInsert.ARM64.readNode s.mem q = LookupStart.record s.mem q := by
  rw [CandidateInsert.ARM64.readNode,LookupStart.record,id_read,copy_range]
  rfl

theorem active_read (loc : CandidateInsert.ARM64.lookup s = (lookupArea l k).base) :
    CandidateInsert.ARM64.active (s.setMem t.mem) = contents l k t.mem := by
  unfold CandidateInsert.ARM64.active contents
  refine congrArg₂ (@List.map Nat Candidate) ?_ (congrArg List.range ?_)
  · funext j
    change (⟨CandidateInsert.ARM64.readNode t.mem (CandidateInsert.ARM64.slot s j),
      t.mem.read64 (CandidateInsert.ARM64.slot s j + 104)⟩ : Candidate) = _
    rw [node_read,candidate,slotBase,CandidateInsert.ARM64.slot,loc]
  · change (t.mem.read64 (CandidateInsert.ARM64.lookup s + 48)).toNat = _
    rw [loc]

end Discv5.LookupStart.ARM64
