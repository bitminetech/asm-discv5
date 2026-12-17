import ImportedProofs.Discv5RequestEnd.RISCV64SearchEntry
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

theorem find_return {u : Machine} {ys} (entry : NodeFind.RISCV64.Entry p u (childPC base .node_find))
    (run : NodeFind.RISCV64.Completed (childPC base .node_find) u t ys) : Returned u t := by
  have abi := RISCV64.discv5_node_find.equal.abi p u t (childPC base .node_find) ys entry run
  obtain ⟨pc,sp,saved,keep⟩ := abi
  exact ⟨pc,sp,saved,Prod.ext (keep.registers .x3 rfl) (keep.registers .x4 rfl)⟩

theorem search_return {u : Machine} {ys} (entry : CandidateFind.RISCV64.Entry p u (childPC base .candidate_find))
    (run : CandidateFind.RISCV64.Completed (childPC base .candidate_find) u t ys) : Returned u t := by
  have abi := RISCV64.discv5_candidate_find.equal.abi p u (childPC base .candidate_find) t ys entry run
  obtain ⟨pc,sp,saved,keep⟩ := abi
  exact ⟨pc,sp,saved,Prod.ext (keep.registers .x3 rfl) (keep.registers .x4 rfl)⟩

end Discv5.RequestEnd.RISCV64
