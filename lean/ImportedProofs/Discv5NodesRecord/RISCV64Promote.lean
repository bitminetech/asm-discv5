import ImportedProofs.Discv5NodesRecord.RISCV64WriteLoad

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {u t : Machine} {r : ENRDecode.CheckedRecord} {q : Request}

set_option maxHeartbeats 3500000 in
/-- A new, unseen peer follows a single uninterrupted execution from
    EmitFound to the counter store and the bounded candidate insertion. -/
theorem Buffered.promote (resume : Buffered d p base s u r 116)
    (e : FrontLoad d p base s linked) (w : LookupLoad l p base s)
    (init : Initial l (reader p s) q) (forward : Forward (inputAt l (reader p s) q) r)
    (before : Unchanged l (reader p u) (reader p s)) {idx : Nat} (slot : l.lookupIndex = some idx)
    (unseen : seenAt l (reader p u) = false) :
    let start := (sendEmit l base u)
    EmitFound.RISCV64.Entry p l.actions.size start (childPC base .emit) ∧
    ∃ b trace, BodyReplay base (link s) u (emitTrace base) start ∧
      EmitFound.RISCV64.Completed (childPC base .emit) start b trace ∧
      trace.length ≤ 5000 ∧
      Buffered d p base s b r 118 ∧ InputsSame l (reader p b) (reader p u) ∧
      Encodes (EmitFound.RISCV64.targetContents p start) (decodedId r) ∧ EmitFound.RISCV64.Result p start b r.record ∧
      Action.RISCV64.buffer p start = l.actions.base ∧
      Action.RISCV64.capacity p start = l.actions.size ∧
      Action.RISCV64.used p start = usedAt l (reader p s) ∧
      peerCount (reader p b) l.lookup ≤ 16 ∧
      lookupAt (reader p b) l.lookup = lookupAt (reader p s) l.lookup ∧
      let n := (lookupAt (reader p b) l.lookup).found
      let mid := counted l p base n b
      BodyReplay base (link s) b (countTrace l base) mid ∧
        Buffered d p base s mid r 121 ∧ RowFrame l (reader p mid) (reader p b) ∧
        lookupAt (reader p mid) l.lookup = {lookupAt (reader p b) l.lookup with found := n+1#64} ∧
        let c := (sendInsert l base mid)
        CandidateInsert.RISCV64.Entry p c (childPC base .insert) ∧
        ∃ t insertions, BodyReplay base (link s) mid (insertTrace base) c ∧
          CandidateInsert.RISCV64.Completed (childPC base .insert) c t insertions ∧
          insertions.length ≤ 26000 ∧
          Buffered d p base s t r 125 ∧ DataSame l (reader p c) (reader p mid) ∧
          RowFrame l (reader p t) (reader p mid) ∧
          lookupAt (reader p t) l.lookup = {lookupAt (reader p c) l.lookup with
            active := (insertion (reader p c) l.selfId.base l.lookup l.view.base).2} ∧
          Outcome resume.ok (reader p s) q (reader p t)
            (EmitFound.reference l.actions.size (usedAt l (reader p s)) (EmitFound.RISCV64.targetContents p start) r.record) ∧
          RoutingFrame l (reader p t) (reader p s) ∧ QueueSame l (reader p t) (reader p b) := by
  obtain ⟨entry,b,events,path,done,bound,afterEmit,emitted,identity,result,buf,cap,used,limit,row⟩ :=
    resume.publish e.valid e.header e.returnSite w.emitPC w.emitApart init before slot w.ready w.emit
  refine ⟨entry,b,events,path,done,bound,afterEmit,emitted,identity,result,buf,cap,used,limit,row,?_⟩
  let n := (lookupAt (reader p b) l.lookup).found
  obtain ⟨countedPath,afterCount,frame,update⟩ :=
    afterEmit.increment e.valid e.header e.returnSite slot n limit rfl
      (w.counter b afterEmit.live) (w.update b afterEmit.live n) w.cont w.distinct w.normal
  refine ⟨countedPath,afterCount,frame,update,?_⟩
  exact Buffered.finish_new init forward before resume.peer unseen identity emitted frame update
    afterCount e.valid e.header e.returnSite slot w.insertPC w.stackApart w.unique w.insert

end Discv5.NodesRecord.RISCV64
