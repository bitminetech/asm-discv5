import Proofs.Discv5NodesRecordPost
import ImportedProofs.Discv5NodesRecord.RISCV64Route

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

open Discv5.OnAddNode.RISCV64 (NodeSite NodeResult)
open Discv5.NodeAdd.RISCV64 (Completed)

variable {code : Region}

set_option maxHeartbeats 3000000 in
theorem Buffered.commit (resume : Buffered d p base s u r 125) (v : l.Valid)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    (text : l.ProtectedText code)
    {request : Request} {action : Option EmitFound.Record}
    (init : Initial l (reader p s) request)
    (forward : Forward (inputAt l (reader p s) request) r)
    (frame : RoutingFrame l (reader p u) (reader p s))
    (outcome : Outcome resume.ok (reader p s) request (reader p u) action)
    (separate : ∀ a b, VisibleByte l a → l.childStack.Contains b ∨ l.stateRegion.Contains b →
      p.physical a = p.physical b → a = b)
    (aligned : Sail.BitVec.access (childPC base .addNode) 0 = 0#1)
    (site : NodeSite (l.routing d.wire code) p (sendAdd l base u) (childPC base .addNode)) :
    let b := (sendAdd l base u)
    BodyReplay base (link s) u (addTrace base) b ∧ DataSame l (reader p b) (reader p u) ∧
    let q := l.routing d.wire code
    NodeAdd.RISCV64.Entry p b (childPC base .addNode) r.record ∧
    ∃ z events t, Completed (childPC base .addNode) b z events ∧ events.length ≤ OnAddNode.Target.riscv64.nodeSteps ∧
      NodeResult p b z r.record (reference decompressKey verifySignature (inputAt l (reader p s) request) l.descriptor).routing ∧
      BodyReplay base (link s) z (exitTrace s base) t ∧ Restored p s t ∧ t.mem = z.mem ∧
      (∀ a : Address, (∀ addr, a = p.physical addr →
        ¬q.nodeStack.Contains addr ∧ ¬q.table.Contains addr ∧ ¬q.timer.Contains addr) →
        z.mem[a.toNat]? = b.mem[a.toNat]?) ∧
      Outcome resume.ok (reader p s) request (reader p t) action ∧
      QueueSame l (reader p t) (reader p u) ∧
      (∀ idx, l.lookupIndex = some idx → peerCount (reader p t) l.lookup ≤ 16) := by
  intro b
  obtain ⟨call,prior,entry,z,events,t,done,bound,routing,tail,restored,mem,outer⟩ :=
    resume.route v h loan text frame init.ptr aligned site
  have decision : NodeAdd.reference ((reader p s).table l.workspace.base)
      (OnAddNode.routed d.wire r (accepted_key resume.ok)) =
      (reference decompressKey verifySignature (inputAt l (reader p s) request) l.descriptor).routing :=
    outcome.1
  rw [decision] at routing
  have equal (a : Address) (hit : VisibleByte l a) : (reader p t).byte a = (reader p b).byte a := by
    obtain ⟨k,table,timer⟩ := VisibleByte.frame v hit d.wire code
    change (t.mem[(p.physical a).toNat]?).getD 0 = _
    rw [mem]
    apply congrArg (fun x : Option (BitVec 8) => x.getD 0) (outer (p.physical a) _)
    intro addr eq
    have geometry := Layout.routing_valid v (OnAddNode.valid_length resume.ok).2 text
    have child (h : (l.routing d.wire code).nodeStack.Contains addr) : l.childStack.Contains addr := by
      rw [OnAddNode.Layout.nodeStack,Layout.routing_child] at h
      exact (Layout.stack_partition v).2.2.2.1.2 addr h
    refine ⟨fun h => k ?_,fun h => table ?_,fun h => timer ?_⟩
    · exact (separate a addr hit (.inl (child h)) eq).symm ▸ h
    · exact (separate a addr hit (.inr ((OnAddNode.Layout.table_inside geometry).2 addr h)) eq).symm ▸ h
    · exact (separate a addr hit (.inr ((OnAddNode.Layout.timer_inside geometry).2 addr h)) eq).symm ▸ h
  have rows : RowSame l (reader p t) (reader p b) := fun i slot a hit => equal a (.inr ⟨i,slot,hit⟩)
  have latest := outcome.transfer v init forward (rows.trans (prior.rows v))
  have queue : QueueSame l (reader p t) (reader p u) := fun a hit =>
    (equal a (.inl hit)).trans (prior a (.inr (.inr hit)))
  exact ⟨call,prior,entry,z,events,t,done,bound,routing,tail,restored,mem,outer,
    latest,queue,fun _ slot => latest.limit init forward slot⟩

end Discv5.NodesRecord.RISCV64
