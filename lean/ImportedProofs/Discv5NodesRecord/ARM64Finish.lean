import Proofs.Discv5NodesRecordARM64InsertLoad
import Equal.Discv5CandidateInsertARM64
import ImportedProofs.Discv5NodesRecord.ARM64Publish
import ImportedProofs.Discv5NodesRecord.ARM64Inspect

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.ARM64 (atBase)
open Arm64
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {s u : State}

open Discv5.OnAddNode (RecordAt Published selected)

open Discv5.OnAddNode.ARM64 (reader)

variable {r : ENRDecode.CheckedRecord}

variable {q : Request}

theorem Buffered.finish_new
    {m e : OnAddNode.Reader} {id : Nat → BitVec 8}
    (init : Initial l (reader s) q)
    (forward : Forward (inputAt l (reader s) q) r)
    (before : Unchanged l m (reader s)) (peer : StagedPeer l m r)
    (unseen : seenAt l m = false) (identity : Encodes id (decodedId r))
    (emitted : InputsSame l e m) (countFrame : RowFrame l (reader u) e)
    (inc : lookupAt (reader u) l.lookup =
      {lookupAt e l.lookup with found := (lookupAt e l.lookup).found + 1#64})
    (resume : Buffered d s u r 102) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s) {idx : Nat} (slot : l.lookupIndex = some idx)
    (load : InsertLoad l s) :
    let c := (sendInsert l s.pc u)
    CandidateInsert.ARM64.Entry c ∧
    ∃ t trace, Replay s.pc (continuation s) u (insertTrace s.pc) c ∧
      CandidateInsert.ARM64.Completed c t trace ∧
      trace.length ≤ CandidateInsert.ARM64.retirementBudget ∧
      Buffered d s t r 106 ∧ DataSame l (reader c) (reader u) ∧
      RowFrame l (reader t) (reader u) ∧
      lookupAt (reader t) l.lookup = {lookupAt (reader c) l.lookup with
        active := (insertion (reader c) l.selfId.base l.lookup l.view.base).2} ∧
      Outcome resume.ok (reader s) q (reader t)
        (EmitFound.reference l.actions.size (usedAt l (reader s)) id r.record) ∧
      RoutingFrame l (reader t) (reader s) ∧ QueueSame l (reader t) e := by
  have beforeCall : DataSame l (reader (sendInsert l s.pc u)) (reader u) := fun _ _ => rfl
  have common := (countFrame.routing v).trans ((emitted.routing v).trans before.routing)
  have state := (((beforeCall.row.routing v).trans common).table v init).1
  have after := counted_before_insert v init slot (emitted.before_lookup v init slot before) inc beforeCall
  have limit : peerCount (reader (sendInsert l s.pc u)) l.lookup ≤ 16 := by
    rw [lookup_count (l := l) (m := reader (sendInsert l s.pc u)) (n := reader s) (by rw [after])]
    exact init.limit idx slot
  have run := Buffered.insert ARM64.discv5_candidate_insert.equal resume v h loan slot
    state limit load
  generalize sendInsert l s.pc u = child at run ⊢
  obtain ⟨entry,t,trace,path,done,bound,next,prior,frame,update⟩ := run
  exact ⟨entry,t,trace,path,done,bound,next,prior,frame,update,
    Outcome.fresh resume.ok forward v init slot before peer unseen identity emitted countFrame inc prior frame update⟩

end Discv5.NodesRecord.ARM64
