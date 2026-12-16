import Proofs.Discv5NodesRecordARM64RoutingLoad
import ImportedProofs.Discv5NodesRecord.ARM64Routed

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
theorem Buffered.route (resume : Buffered d s u r 106) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (text : l.ProtectedText code)
    (frame : ∀ a, l.context.Contains a ∨ l.stateRegion.Contains a →
      ¬LookupWrite l a → (reader u).byte a = (reader s).byte a)
    (ptr : (reader s).word (l.workspace.base+8#64) = l.state)
    (load : RoutingLoad l d.wire code s) :
    let b := (sendAdd l s.pc u)
    Replay s.pc (continuation s) u (addTrace s.pc) b ∧ DataSame l (reader b) (reader u) ∧
    let q := l.routing d.wire code
    NodeAdd.ARM64.Entry b r.record ∧
    ∃ z events t, Completed b z events ∧ events.length ≤ OnAddNode.Target.arm64.nodeSteps ∧
      NodeResult b z r.record (NodeAdd.reference ((reader s).table l.workspace.base) (OnAddNode.routed d.wire r (accepted_key resume.ok))) ∧
      Replay s.pc (continuation s) z (finishTrace s) t ∧ Restored s t ∧ t.mem = z.mem ∧
      Retained l s z ∧
      (∀ a, ¬q.nodeStack.Contains a → ¬q.table.Contains a → ¬q.timer.Contains a →
        z.mem.cells a = b.mem.cells a) ∧
      (∀ a, z.mem.perm a = s.mem.perm a) := by
  intro b
  have cursor : Cursor s 106 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  have path := send_add h.save cursor resume.work
  have saved : Retained l s b := ⟨resume.retained.cells,resume.retained.perm⟩
  obtain ⟨state,same⟩ := table_preserved (m := reader u) (n := reader s) v frame ptr
  have site := routing_access load v h saved resume.reads resume.live rfl rfl rfl rfl resume.sp rfl state same
  exact ⟨path,fun _ _ => rfl,route_exit v h loan text site resume.ok resume.resident same saved
    rfl resume.platform resume.fixed⟩

end Discv5.NodesRecord.ARM64
