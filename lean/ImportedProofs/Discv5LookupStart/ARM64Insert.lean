import ImportedProofs.Discv5LookupStart.ARM64Read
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

theorem insert_entries (before : Scanned l i book d code k n s.mem)
    (small : n < NodeFind.slotCount) (hit : (i.nodes n).marker = 1)
    (loc : CandidateInsert.ARM64.lookup s = (lookupArea l k).base)
    (node : CandidateInsert.ARM64.node s = (memberArea l n).base)
    (localId : CandidateInsert.ARM64.localId s = l.state+72)
    (out : CandidateInsert.ARM64.Returned s t) :
    Filled l i k (n+1) t.mem := by
  have initial : CandidateInsert.ARM64.active s = seededPrefix i n :=
    (active_read (t := s) loc).trans (contents_eq.mpr before.entries)
  apply contents_eq.mp
  have final := out.2.1
  rw [active_read loc,CandidateInsert.ARM64.result,id_read,id_read,node_read,initial,
    localId,loc,node,unique_id before.table.localId,unique_id before.target,
    LookupStart.record_eq.mpr (before.table.member n small hit).1] at final
  rw [seededPrefix_next,seed,if_pos hit]
  exact final

end Discv5.LookupStart.ARM64
