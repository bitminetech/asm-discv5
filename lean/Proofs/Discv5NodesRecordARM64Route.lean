import Proofs.Discv5NodesRecordRoute
import Proofs.Discv5OnAddNodeARM64Run

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline Discv5.NodeAdd
open Arm64
open Discv5.NodeAdd.ARM64

open Discv5.OnAddNode (Decompress Verify Target Published RecordAt PointLaw selected routed TableSame)
open Discv5.OnAddNode.ARM64 (atBase NodeSite NodeResult node_entry node_run)

theorem route_run (checked : Equal Discv5.NodeAdd.ARM64.requirements) (children : CheckedChildren)
    {l : Layout} {wire : ByteArray} {code : Region} {original : NodeAdd.Table} {s : State} {r : ENRDecode.CheckedRecord}
    {dec : Decompress} {ver : Verify} (v : l.Valid) (target : l.target = .arm64)
    (text : l.ProtectedText code)
    (site : NodeSite (l.routing wire code) s) (law : PointLaw dec)
    (ok : selected dec ver wire = some r)
    (raw : RecordAt (atBase s.mem l.record.base) wire)
    (out : Published (atBase s.mem l.output.base) r)
    (same : TableSame (view s) original) :
    Discv5.NodeAdd.ARM64.Entry s r.record ∧
    ∃ t events, Completed s t events ∧ events.length ≤ Target.arm64.nodeSteps ∧
    t.sp = s.sp ∧ t.status = .Running ∧
    Discv5.NodeFind.ARM64.keptMachine t = Discv5.NodeFind.ARM64.keptMachine s ∧
    t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) ∧
    (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat ≤ 30 → t.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    (∀ a, ¬(stack s).Contains a → ¬(tableLoan s).Contains a →
      ¬(refreshLoan s).Contains a → t.mem.cells a = s.mem.cells a) ∧
    (∀ a, t.mem.perm a = s.mem.perm a) ∧
    NodeResult s t r.record (NodeAdd.reference original (routed wire r (accepted_key ok))) := by
  have geometry := Layout.routing_valid v (OnAddNode.valid_length ok).2 text
  have cached : RecordAt (atBase s.mem (recordBase s)) wire := by
    rw [site.recordAt]; exact raw
  have published : Published (atBase s.mem (enrBase s)) r := by
    rw [site.outputAt]; exact out
  refine ⟨node_entry geometry target site law ok cached published,?_⟩
  obtain ⟨_,expected,_⟩ := OnAddNode.route_reference ok original
  have eq : OnAddNode.reference dec ver (view s) wire =
      NodeAdd.reference original (routed wire r (accepted_key ok)) :=
    (same.same_reference dec ver wire).trans expected
  rw [← eq]
  exact node_run checked children geometry target site law ok cached published

end Discv5.NodesRecord.ARM64
