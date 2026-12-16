import Proofs.Discv5NodesRecordPost
import ImportedProofs.Discv5NodesRecord.X86_64Route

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

open Discv5.OnAddNode.X86_64 (NodeSite NodeResult)
open Discv5.NodeAdd.X86_64 (Completed Grants)

variable {code : Region} {g : Grants}

set_option maxHeartbeats 3000000 in
theorem Buffered.commit (resume : Buffered d s u r 92) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (text : l.ProtectedText code)
    {request : Request} {action : Option EmitFound.Record}
    (init : Initial l (reader s) request)
    (forward : Forward (inputAt l (reader s) request) r)
    (frame : RoutingFrame l (reader u) (reader s))
    (outcome : Outcome resume.ok (reader s) request (reader u) action)
    (valid : canonical (childPC s.rip .addNode) = true)
    (site : NodeSite (l.routing d.wire code) g (sendAdd l s.rip u)) :
    let b := (sendAdd l s.rip u)
    Replay s.rip (continuation s) u (addTrace l s.rip) b ∧ DataSame l (reader b) (reader u) ∧
    let q := l.routing d.wire code
    NodeAdd.X86_64.Entry g b r.record ∧
    ∃ z events t, Completed b z events ∧ events.length ≤ OnAddNode.Target.x86_64.nodeSteps ∧
      NodeResult b z r.record (reference decompressKey verifySignature (inputAt l (reader s) request) l.descriptor).routing ∧
      Replay s.rip (continuation s) z (finishTrace s) t ∧ Restored s t ∧ t.mem = z.mem ∧
      (∀ a, ¬q.nodeStack.Contains a → ¬q.table.Contains a → ¬q.timer.Contains a →
        z.mem.read a = b.mem.read a) ∧
      Outcome resume.ok (reader s) request (reader t) action ∧
      QueueSame l (reader t) (reader u) ∧
      (∀ idx, l.lookupIndex = some idx → peerCount (reader t) l.lookup ≤ 16) := by
  have run := resume.route v h loan text frame init.ptr valid site
  generalize hc : sendAdd l s.rip u = child at run ⊢
  intro b
  obtain ⟨call,prior,entry,z,events,t,done,bound,routing,tail,restored,mem,outer⟩ := run
  have decision : NodeAdd.reference ((reader s).table l.workspace.base)
      (OnAddNode.routed d.wire r (accepted_key resume.ok)) =
      (reference decompressKey verifySignature (inputAt l (reader s) request) l.descriptor).routing :=
    outcome.1
  rw [decision] at routing
  have equal (a : Address) (hit : VisibleByte l a) : (reader t).byte a = (reader b).byte a := by
    obtain ⟨k,table,timer⟩ := VisibleByte.frame v hit d.wire code
    change t.mem.read a = _
    rw [mem]
    exact outer a k table timer
  have rows : RowSame l (reader t) (reader b) := fun i slot a hit => equal a (.inr ⟨i,slot,hit⟩)
  have latest := outcome.transfer v init forward (rows.trans (prior.rows v))
  have queue : QueueSame l (reader t) (reader u) := fun a hit =>
    (equal a (.inl hit)).trans (prior a (.inr (.inr hit)))
  exact ⟨call,prior,entry,z,events,t,done,bound,routing,tail,restored,mem,outer,
    latest,queue,fun _ slot => latest.limit init forward slot⟩

end Discv5.NodesRecord.X86_64
