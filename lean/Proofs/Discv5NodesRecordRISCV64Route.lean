import Proofs.Discv5NodesRecordRoute
import Proofs.Discv5OnAddNodeRISCV64Run

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline Discv5.NodeAdd
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Access Placement view savedGpr)
open Discv5.NodeAdd.RISCV64

open Discv5.OnAddNode (Decompress Verify Target Published RecordAt PointLaw selected routed TableSame)
open Discv5.OnAddNode.RISCV64 (atBase NodeSite NodeResult node_entry node_run)

theorem route_run (checked : Equal Discv5.NodeAdd.RISCV64.requirements)
    {l : Layout} {wire : ByteArray} {code : Region} {original : NodeAdd.Table} {p : Placement} {base : Address} {s : Machine} {r : ENRDecode.CheckedRecord}
    {dec : Decompress} {ver : Verify} (v : l.Valid) (target : l.target = .riscv64)
    (text : l.ProtectedText code)
    (site : NodeSite (l.routing wire code) p s base) (law : PointLaw dec)
    (ok : selected dec ver wire = some r)
    (raw : RecordAt (atBase (view p s) l.record.base) wire)
    (out : Published (atBase (view p s) l.output.base) r)
    (same : TableSame (tableView p s) original) :
    Discv5.NodeAdd.RISCV64.Entry p s base r.record ∧
    ∃ t events, Completed base s t events ∧ events.length ≤ Target.riscv64.nodeSteps ∧
    t.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr s i) ∧
    Frame p s t ∧
    NodeResult p s t r.record (NodeAdd.reference original (routed wire r (accepted_key ok))) := by
  have geometry := Layout.routing_valid v (OnAddNode.valid_length ok).2 text
  have cached : RecordAt (atBase (view p s) (recordBase s)) wire := by
    rw [recordBase,site.x12]; exact raw
  have published : Published (atBase (view p s) (enrBase s)) r := by
    rw [enrBase,site.x11]; exact out
  refine ⟨node_entry geometry target site law ok cached published,?_⟩
  obtain ⟨_,expected,_⟩ := OnAddNode.route_reference ok original
  have eq : OnAddNode.reference dec ver (tableView p s) wire =
      NodeAdd.reference original (routed wire r (accepted_key ok)) :=
    (same.same_reference dec ver wire).trans expected
  rw [← eq]
  exact node_run checked geometry target site law ok cached published

end Discv5.NodesRecord.RISCV64
