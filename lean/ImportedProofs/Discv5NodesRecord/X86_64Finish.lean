import Proofs.Discv5NodesRecordX86_64InsertLoad
import Equal.Discv5CandidateInsertX86_64
import ImportedProofs.Discv5NodesRecord.X86_64Publish
import ImportedProofs.Discv5NodesRecord.X86_64Inspect

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.X86_64 (atBase)
open X86
open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {s u : Cpu}

open Discv5.OnAddNode (RecordAt Published selected)
open Discv5.Bucket.X86_64 (offset_in writeN_outside read_write_word)

open Discv5.OnAddNode.X86_64 (reader)

variable {r : ENRDecode.CheckedRecord}

variable {q : Request}

theorem Buffered.insert_data (resume : Buffered d s u r 88) (v : l.Valid)
    (h : HeaderEntry l s) :
    let c := sendInsert l s.rip u
    DataSame l (reader c) (reader u) := by
  intro c
  have link : u.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [resume.sp]
    exact eq
  have pushed : Linked l u c (sitePC s.rip 92) :=
    congrArg (fun addr => u.mem.writeSize .q addr (sitePC s.rip 92)) link
  generalize hc : sendInsert l s.rip u = child
  change c = child at hc
  rw [hc] at pushed ⊢
  have same : DataSame l (reader child) (reader u) :=
    fun a hit => pushed.outside v h.target a (hit.link v)
  exact same

theorem Buffered.finish_new
    {m e : OnAddNode.Reader} {id : Nat → BitVec 8}
    (init : Initial l (reader s) q)
    (forward : Forward (inputAt l (reader s) q) r)
    (before : Unchanged l m (reader s)) (peer : StagedPeer l m r)
    (unseen : seenAt l m = false) (identity : Encodes id (decodedId r))
    (emitted : InputsSame l e m) (countFrame : RowFrame l (reader u) e)
    (inc : lookupAt (reader u) l.lookup =
      {lookupAt e l.lookup with found := (lookupAt e l.lookup).found + 1#64})
    (resume : Buffered d s u r 88) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s) {idx : Nat} (slot : l.lookupIndex = some idx)
    {auth : CandidateFind.X86_64.Authority} (valid : canonical (childPC s.rip .insert) = true)
    (load : InsertLoad l auth s) :
    let c := (sendInsert l s.rip u)
    CandidateInsert.X86_64.Entry auth c ∧
    ∃ t trace, Replay s.rip (continuation s) u (insertTrace l s.rip) c ∧
      CandidateInsert.X86_64.Completed c t trace ∧
      trace.length ≤ 10000 ∧
      Buffered d s t r 92 ∧ DataSame l (reader c) (reader u) ∧
      RowFrame l (reader t) (reader u) ∧
      lookupAt (reader t) l.lookup = {lookupAt (reader c) l.lookup with
        active := (insertion (reader c) l.selfId.base l.lookup l.view.base).2} ∧
      Outcome resume.ok (reader s) q (reader t)
        (EmitFound.reference l.actions.size (usedAt l (reader s)) id r.record) ∧
      RoutingFrame l (reader t) (reader s) ∧ QueueSame l (reader t) e := by
  have beforeCall : DataSame l (reader (sendInsert l s.rip u)) (reader u) := resume.insert_data v h
  have common := (countFrame.routing v).trans ((emitted.routing v).trans before.routing)
  have state := (((beforeCall.row.routing v).trans common).table v init).1
  have after := counted_before_insert v init slot (emitted.before_lookup v init slot before) inc beforeCall
  have limit : peerCount (reader (sendInsert l s.rip u)) l.lookup ≤ 16 := by
    rw [lookup_count (l := l) (m := reader (sendInsert l s.rip u)) (n := reader s) (by rw [after])]
    exact init.limit idx slot
  have run := Buffered.insert X86_64.discv5_candidate_insert.equal resume v h loan slot
    valid state limit load
  generalize sendInsert l s.rip u = child at run ⊢
  obtain ⟨entry,t,trace,path,done,bound,next,prior,frame,update⟩ := run
  exact ⟨entry,t,trace,path,done,bound,next,prior,frame,update,
    Outcome.fresh resume.ok forward v init slot before peer unseen identity emitted countFrame inc prior frame update⟩

end Discv5.NodesRecord.X86_64
