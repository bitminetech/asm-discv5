import ImportedProofs.Discv5NodesRecord.ARM64WriteLoad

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

set_option maxHeartbeats 3500000 in
/-- A new, unseen peer follows a single uninterrupted execution from
    EmitFound to the counter store and the bounded candidate insertion. -/
theorem Buffered.promote (resume : Buffered d s u r 97)
    (e : FrontLoad d s images) (w : LookupLoad l s)
    (init : Initial l (reader s) q) (forward : Forward (inputAt l (reader s) q) r)
    (before : Unchanged l (reader u) (reader s)) {idx : Nat} (slot : l.lookupIndex = some idx)
    (unseen : seenAt l (reader u) = false) :
    let start := (sendEmit l s.pc u)
    EmitFound.ARM64.Entry l.actions.size start ∧
    ∃ b trace, Replay s.pc (continuation s) u (emitTrace s.pc) start ∧
      EmitFound.ARM64.Completed start b trace ∧
      trace.length ≤ 3046 ∧
      Buffered d s b r 99 ∧ InputsSame l (reader b) (reader u) ∧
      Encodes (EmitFound.ARM64.idBytes start) (decodedId r) ∧ EmitFound.ARM64.Result start b r.record ∧
      Action.ARM64.buffer start = l.actions.base ∧
      Action.ARM64.capacity start = l.actions.size ∧
      Action.ARM64.used start = usedAt l (reader s) ∧
      peerCount (reader b) l.lookup ≤ 16 ∧
      lookupAt (reader b) l.lookup = lookupAt (reader s) l.lookup ∧
      let n := (lookupAt (reader b) l.lookup).found
      let mid := counted l s.pc n b
      Replay s.pc (continuation s) b (countTrace l s.pc) mid ∧
        Buffered d s mid r 102 ∧ RowFrame l (reader mid) (reader b) ∧
        lookupAt (reader mid) l.lookup = {lookupAt (reader b) l.lookup with found := n+1#64} ∧
        let c := (sendInsert l s.pc mid)
        CandidateInsert.ARM64.Entry c ∧
        ∃ t insertions, Replay s.pc (continuation s) mid (insertTrace s.pc) c ∧
          CandidateInsert.ARM64.Completed c t insertions ∧
          insertions.length ≤ CandidateInsert.ARM64.retirementBudget ∧
          Buffered d s t r 106 ∧ DataSame l (reader c) (reader mid) ∧
          RowFrame l (reader t) (reader mid) ∧
          lookupAt (reader t) l.lookup = {lookupAt (reader c) l.lookup with
            active := (insertion (reader c) l.selfId.base l.lookup l.view.base).2} ∧
          Outcome resume.ok (reader s) q (reader t)
            (EmitFound.reference l.actions.size (usedAt l (reader s)) (EmitFound.ARM64.idBytes start) r.record) ∧
          RoutingFrame l (reader t) (reader s) ∧ QueueSame l (reader t) (reader b) := by
  obtain ⟨entry,b,events,path,done,bound,afterEmit,emitted,identity,result,buf,cap,used,limit,row⟩ :=
    resume.publish e.valid e.header e.returnSite init before slot w.ready w.emit
  refine ⟨entry,b,events,path,done,bound,afterEmit,emitted,identity,result,buf,cap,used,limit,row,?_⟩
  let n := (lookupAt (reader b) l.lookup).found
  have write : b.mem.canWrite l.found.base 8 = true := by
    rw [Memory.canWrite,same_grant afterEmit.retained.perm]
    exact w.update
  obtain ⟨countedPath,afterCount,frame,update⟩ :=
    afterEmit.increment e.valid e.header e.returnSite slot n limit rfl (afterEmit.reads _ _ w.counter) write
  refine ⟨countedPath,afterCount,frame,update,?_⟩
  exact Buffered.finish_new init forward before resume.peer unseen identity emitted frame update
    afterCount e.valid e.header e.returnSite slot w.insert

end Discv5.NodesRecord.ARM64
