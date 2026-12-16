import ImportedProofs.Discv5NodesRecord.ARM64EmitTrace

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.ARM64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : State} {images : Binding} {u t : State} {r : ENRDecode.CheckedRecord} {q : Request}


variable {v y z : State} {idx : Nat}
    {g : LookupLoad l s} {h : LookupLoad l t}


structure InsertFields (l : Layout) (s c : State) (q : Request)
    (r : ENRDecode.CheckedRecord) : Prop where
  pc : c.pc = childPC s.pc .insert
  sp : c.sp = l.childSP
  ret : CandidateInsert.ARM64.returnPC c = sitePC s.pc 106
  work : CandidateInsert.ARM64.scratch c = l.workspace.base
  self : CandidateInsert.ARM64.localId c = l.selfId.base
  row : CandidateInsert.ARM64.lookup c = l.lookup
  node : CandidateInsert.ARM64.node c = l.view.base
  localNode : (reader c).node l.selfId.base = (inputAt l (reader s) q).table.localId
  incoming : (reader c).node l.view.base = decodedId r
  keys : RowPublic l (reader c) (reader s)

private theorem insert_fields (valid : l.Valid)
    (init : Initial l (reader s) q) (ready : Buffered d s u r 102)
    (frame : RoutingFrame l (reader u) (reader s))
    (prior : DataSame l (reader (sendInsert l s.pc u)) (reader u))
    (keys : RowPublic l (reader (sendInsert l s.pc u)) (reader s)) :
    InsertFields l s (sendInsert l s.pc u) q r := by
  let c := sendInsert l s.pc u
  obtain ⟨state,id⟩ := ((prior.row.routing valid).trans frame).table valid init
  have incoming := (prior.peer valid ready.peer).node
  exact ⟨rfl,ready.sp,rfl,rfl,congrArg (fun addr => addr+72#64) state,rfl,rfl,id,incoming,keys⟩

theorem RecordRun.insert_fields {events : EmitFound.ARM64.Transcript} {tr : List CandidateInsert.ARM64.Access}
    (run : RecordRun d r g u y events tr)
    (valid : l.Valid) (slot : l.lookupIndex = some idx)
    (init : Initial l (reader s) q) (before : Unchanged l (reader u) (reader s)) :
    ∃ c, CandidateInsert.ARM64.Entry c ∧
      CandidateInsert.ARM64.Completed c y tr ∧ InsertFields l s c q r := by
  obtain ⟨_,b,_,_,_,_,kept,_,_,_,_,_,_,row,_,afterCount,frame,update,child,_,ins,_,_,prior,_⟩ := run
  have common := (frame.routing valid).trans ((kept.routing valid).trans before.routing)
  have inc := counted_before_insert valid init slot row update prior
  refine ⟨_,child,ins,Discv5.NodesRecord.ARM64.insert_fields valid init afterCount common prior ?_⟩
  unfold RowPublic
  rw [inc]
  rfl

end Discv5.NodesRecord.ARM64
