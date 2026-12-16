import ImportedProofs.Discv5NodesRecord.X86_64WriteLoad

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.X86_64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : Cpu} {mode : LinkLayout} {u t : Cpu} {r : ENRDecode.CheckedRecord} {q : Request}

set_option maxHeartbeats 3500000 in
/-- A new, unseen peer follows a single uninterrupted execution from
    EmitFound to the counter store and the bounded candidate insertion. -/
theorem Buffered.promote (resume : Buffered d s u r 85)
    (e : FrontLoad d s mode) (w : LookupLoad l s)
    (init : Initial l (reader s) q) (forward : Forward (inputAt l (reader s) q) r)
    (before : Unchanged l (reader u) (reader s)) {idx : Nat} (slot : l.lookupIndex = some idx)
    (unseen : seenAt l (reader u) = false) :
    let start := (sendEmit l s.rip u)
    EmitFound.X86_64.Entry w.emitGrant l.actions.size start ∧
    ∃ b trace, Replay s.rip (continuation s) u (emitTrace l s.rip) start ∧
      EmitFound.X86_64.Completed start b trace ∧
      trace.length ≤ 1000 ∧
      Buffered d s b r 87 ∧ InputsSame l (reader b) (reader u) ∧
      Encodes (EmitFound.X86_64.idBytes start) (decodedId r) ∧ EmitFound.X86_64.Result start b r.record ∧
      Action.X86_64.buffer start = l.actions.base ∧
      Action.X86_64.capacity start = l.actions.size ∧
      Action.X86_64.used start = usedAt l (reader s) ∧
      peerCount (reader b) l.lookup ≤ 16 ∧
      lookupAt (reader b) l.lookup = lookupAt (reader s) l.lookup ∧
      let n := (lookupAt (reader b) l.lookup).found
      let mid := counted l s.rip n b
      Replay s.rip (continuation s) b (countTrace l s.rip) mid ∧
        Buffered d s mid r 88 ∧ RowFrame l (reader mid) (reader b) ∧
        lookupAt (reader mid) l.lookup = {lookupAt (reader b) l.lookup with found := n+1#64} ∧
        let c := (sendInsert l s.rip mid)
        CandidateInsert.X86_64.Entry w.insertGrant c ∧
        ∃ t insertions, Replay s.rip (continuation s) mid (insertTrace l s.rip) c ∧
          CandidateInsert.X86_64.Completed c t insertions ∧
          insertions.length ≤ 10000 ∧
          Buffered d s t r 92 ∧ DataSame l (reader c) (reader mid) ∧
          RowFrame l (reader t) (reader mid) ∧
          lookupAt (reader t) l.lookup = {lookupAt (reader c) l.lookup with
            active := (insertion (reader c) l.selfId.base l.lookup l.view.base).2} ∧
          Outcome resume.ok (reader s) q (reader t)
            (EmitFound.reference l.actions.size (usedAt l (reader s)) (EmitFound.X86_64.idBytes start) r.record) ∧
          RoutingFrame l (reader t) (reader s) ∧ QueueSame l (reader t) (reader b) := by
  obtain ⟨entry,b,events,path,done,bound,afterEmit,emitted,identity,result,buf,cap,used,limit,row⟩ :=
    resume.publish e.valid e.header e.returnSite w.emitPC init before slot w.ready w.emit
  refine ⟨entry,b,events,path,done,bound,afterEmit,emitted,identity,result,buf,cap,used,limit,row,?_⟩
  let n := (lookupAt (reader b) l.lookup).found
  obtain ⟨countedPath,afterCount,frame,update⟩ :=
    afterEmit.increment e.valid e.header e.returnSite slot n limit rfl
  refine ⟨countedPath,afterCount,frame,update,?_⟩
  exact Buffered.finish_new init forward before resume.peer unseen identity emitted frame update
    afterCount e.valid e.header e.returnSite slot w.insertPC w.insert

end Discv5.NodesRecord.X86_64
