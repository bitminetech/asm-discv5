import ImportedProofs.Discv5LookupStart.X86_64Read
namespace Discv5.LookupStart.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem insert_entries (before : Scanned l i book d code k n (byteView s.mem))
    (small : n < NodeFind.slotCount) (hit : (i.nodes n).marker = 1)
    (loc : CandidateInsert.X86_64.lookup s = (lookupArea l k).base)
    (node : CandidateInsert.X86_64.node s = (memberArea l n).base)
    (localId : CandidateInsert.X86_64.localId s = l.state+72)
    (out : CandidateInsert.X86_64.Returned s t) :
    Filled l i k (n+1) (byteView t.mem) := by
  have initial : CandidateInsert.X86_64.active s s = seededPrefix i n :=
    (active_read (t := s) loc).trans (contents_eq.mpr before.entries)
  apply contents_eq.mp
  have final := out.2.1
  rw [active_read loc,CandidateInsert.X86_64.result,id_read,id_read,node_read,initial,
    localId,loc,node,unique_id before.table.localId,unique_id before.target,
    LookupStart.record_eq.mpr (before.table.member n small hit).1] at final
  rw [seededPrefix_next,seed,if_pos hit]
  exact final

end Discv5.LookupStart.X86_64
