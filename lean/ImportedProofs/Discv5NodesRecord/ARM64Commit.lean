import Proofs.Discv5NodesRecordPost
import ImportedProofs.Discv5NodesRecord.ARM64Route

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

open Discv5.OnAddNode.ARM64 (NodeSite NodeResult)
open Discv5.NodeAdd.ARM64 (Completed)

variable {code : Region}

set_option maxHeartbeats 3000000 in
theorem Buffered.commit (resume : Buffered d s u r 106) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (text : l.ProtectedText code)
    {request : Request} {action : Option EmitFound.Record}
    (init : Initial l (reader s) request)
    (forward : Forward (inputAt l (reader s) request) r)
    (frame : RoutingFrame l (reader u) (reader s))
    (outcome : Outcome resume.ok (reader s) request (reader u) action)
    (load : RoutingLoad l d.wire code s) :
    let b := (sendAdd l s.pc u)
    Replay s.pc (continuation s) u (addTrace s.pc) b ∧ DataSame l (reader b) (reader u) ∧
    let q := l.routing d.wire code
    NodeAdd.ARM64.Entry b r.record ∧
    ∃ z events t, Completed b z events ∧ events.length ≤ OnAddNode.Target.arm64.nodeSteps ∧
      NodeResult b z r.record (reference decompressKey verifySignature (inputAt l (reader s) request) l.descriptor).routing ∧
      Replay s.pc (continuation s) z (finishTrace s) t ∧ Restored s t ∧ t.mem = z.mem ∧
      Retained l s z ∧
      (∀ a, ¬q.nodeStack.Contains a → ¬q.table.Contains a → ¬q.timer.Contains a →
        z.mem.cells a = b.mem.cells a) ∧
      (∀ a, z.mem.perm a = s.mem.perm a) ∧
      Outcome resume.ok (reader s) request (reader t) action ∧
      QueueSame l (reader t) (reader u) ∧
      (∀ idx, l.lookupIndex = some idx → peerCount (reader t) l.lookup ≤ 16) := by
  intro b
  obtain ⟨call,prior,entry,z,events,t,done,bound,routing,tail,restored,mem,keep,outer,perm⟩ :=
    resume.route v h loan text frame init.ptr load
  have decision : NodeAdd.reference ((reader s).table l.workspace.base)
      (OnAddNode.routed d.wire r (accepted_key resume.ok)) =
      (reference decompressKey verifySignature (inputAt l (reader s) request) l.descriptor).routing :=
    outcome.1
  rw [decision] at routing
  have equal (a : Address) (hit : VisibleByte l a) : (reader t).byte a = (reader b).byte a := by
    obtain ⟨k,table,timer⟩ := VisibleByte.frame v hit d.wire code
    change t.mem.read8 a = (sendAdd l s.pc u).mem.read8 a
    rw [mem,Memory.read8,Memory.read8,outer a k table timer]
  have rows : RowSame l (reader t) (reader b) := fun i slot a hit => equal a (.inr ⟨i,slot,hit⟩)
  have latest := outcome.transfer v init forward (rows.trans (prior.rows v))
  have queue : QueueSame l (reader t) (reader u) := fun a hit =>
    (equal a (.inl hit)).trans (prior a (.inr (.inr hit)))
  exact ⟨call,prior,entry,z,events,t,done,bound,routing,tail,restored,mem,keep,outer,perm,
    latest,queue,fun _ slot => latest.limit init forward slot⟩

end Discv5.NodesRecord.ARM64
