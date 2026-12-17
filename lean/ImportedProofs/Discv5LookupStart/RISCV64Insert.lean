import ImportedProofs.Discv5LookupStart.RISCV64Read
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

theorem insert_entries (before : Scanned l i book d code k n (ramView p s))
    (small : n < NodeFind.slotCount) (hit : (i.nodes n).marker = 1)
    (loc : CandidateInsert.RISCV64.lookup s = (lookupArea l k).base)
    (node : CandidateInsert.RISCV64.node s = (memberArea l n).base)
    (localId : CandidateInsert.RISCV64.localId p s = l.state+72)
    (out : CandidateInsert.RISCV64.Returned p s t) :
    Filled l i k (n+1) (ramView p t) := by
  have initial : CandidateInsert.RISCV64.active p s s = seededPrefix i n :=
    (active_read (p := p) (t := s) loc).trans (contents_eq.mpr before.entries)
  apply contents_eq.mp
  have final := out.2.1
  rw [active_read loc,CandidateInsert.RISCV64.result,id_read,id_read,node_read,initial,
    localId,loc,node,unique_id before.table.localId,unique_id before.target,
    LookupStart.record_eq.mpr (before.table.member n small hit).1] at final
  rw [seededPrefix_next,seed,if_pos hit]
  exact final

end Discv5.LookupStart.RISCV64
