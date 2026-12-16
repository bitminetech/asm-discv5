import Proofs.Discv5NodesRecordRISCV64InsertLoad
import Equal.Discv5CandidateInsertRISCV64
import ImportedProofs.Discv5NodesRecord.RISCV64Publish
import ImportedProofs.Discv5NodesRecord.RISCV64Inspect

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.RISCV64 (atBase)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s u : Machine}

open Discv5.OnAddNode (RecordAt Published selected)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {r : ENRDecode.CheckedRecord}

variable {q : Request}

theorem Buffered.finish_new
    {m e : OnAddNode.Reader} {id : Nat → BitVec 8}
    (init : Initial l (reader p s) q)
    (forward : Forward (inputAt l (reader p s) q) r)
    (before : Unchanged l m (reader p s)) (peer : StagedPeer l m r)
    (unseen : seenAt l m = false) (identity : Encodes id (decodedId r))
    (emitted : InputsSame l e m) (countFrame : RowFrame l (reader p u) e)
    (inc : lookupAt (reader p u) l.lookup =
      {lookupAt e l.lookup with found := (lookupAt e l.lookup).found + 1#64})
    (resume : Buffered d p base s u r 121) (v : l.Valid)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s) {idx : Nat} (slot : l.lookupIndex = some idx)
    (aligned : Sail.BitVec.access (childPC base .insert) 0 = 0#1)
    (apart : ∀ a b, DataByte l a → l.childStack.Contains b → p.physical a ≠ p.physical b)
    (sameAddress : ∀ a b, DataByte l a → l.candidates.Contains b → p.physical a = p.physical b → a = b)
    (load : InsertLoad l p s base) :
    let c := (sendInsert l base u)
    CandidateInsert.RISCV64.Entry p c (childPC base .insert) ∧
    ∃ t trace, BodyReplay base (link s) u (insertTrace base) c ∧
      CandidateInsert.RISCV64.Completed (childPC base .insert) c t trace ∧
      trace.length ≤ 26000 ∧
      Buffered d p base s t r 125 ∧ DataSame l (reader p c) (reader p u) ∧
      RowFrame l (reader p t) (reader p u) ∧
      lookupAt (reader p t) l.lookup = {lookupAt (reader p c) l.lookup with
        active := (insertion (reader p c) l.selfId.base l.lookup l.view.base).2} ∧
      Outcome resume.ok (reader p s) q (reader p t)
        (EmitFound.reference l.actions.size (usedAt l (reader p s)) id r.record) ∧
      RoutingFrame l (reader p t) (reader p s) ∧ QueueSame l (reader p t) e := by
  have beforeCall : DataSame l (reader p (sendInsert l base u)) (reader p u) := fun _ _ => rfl
  have common := (countFrame.routing v).trans ((emitted.routing v).trans before.routing)
  have state := (((beforeCall.row.routing v).trans common).table v init).1
  have after := counted_before_insert v init slot (emitted.before_lookup v init slot before) inc beforeCall
  have limit : peerCount (reader p (sendInsert l base u)) l.lookup ≤ 16 := by
    rw [lookup_count (l := l) (m := reader p (sendInsert l base u)) (n := reader p s) (by rw [after])]
    exact init.limit idx slot
  have run := Buffered.insert RISCV64.discv5_candidate_insert.equal resume v h loan slot
    aligned apart sameAddress state limit load
  generalize sendInsert l base u = child at run ⊢
  obtain ⟨entry,t,trace,path,done,bound,next,prior,frame,update⟩ := run
  exact ⟨entry,t,trace,path,done,bound,next,prior,frame,update,
    Outcome.fresh resume.ok forward v init slot before peer unseen identity emitted countFrame inc prior frame update⟩

end Discv5.NodesRecord.RISCV64
