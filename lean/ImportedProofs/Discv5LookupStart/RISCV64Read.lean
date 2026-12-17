import ImportedProofs.Discv5LookupStart.Material
import Proofs.Discv5LookupStartRISCV64FullExit
import Equal.Discv5LookupAdvanceRISCV64
import Equal.Discv5CandidateInsertRISCV64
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

theorem id_read : CandidateInsert.RISCV64.identifier (view p s) q = value (ramView p s) q := by
  rfl

theorem node_read : CandidateInsert.RISCV64.readNode (view p s) q = LookupStart.record (ramView p s) q := by
  rw [CandidateInsert.RISCV64.readNode,LookupStart.record,id_read]
  rfl

theorem active_read (loc : CandidateInsert.RISCV64.lookup s = (lookupArea l k).base) :
    CandidateInsert.RISCV64.active p s t = contents l k (ramView p t) := by
  unfold CandidateInsert.RISCV64.active contents
  refine congrArg₂ (@List.map Nat Candidate) ?_ (congrArg List.range ?_)
  · funext j
    change (⟨CandidateInsert.RISCV64.readNode (view p t) (CandidateInsert.RISCV64.slot s j),
      mappedBytes (view p t) (CandidateInsert.RISCV64.slot s j + 104) 8⟩ : Candidate) = _
    rw [node_read,candidate,slotBase,CandidateInsert.RISCV64.slot,loc,view_word]
  · rw [CandidateInsert.RISCV64.count,CandidateInsert.RISCV64.countAddress,loc,view_word]
    rfl

end Discv5.LookupStart.RISCV64
