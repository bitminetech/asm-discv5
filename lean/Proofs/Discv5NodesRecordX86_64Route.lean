import Proofs.Discv5NodesRecordRoute
import Proofs.Discv5OnAddNodeX86_64Run

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline Discv5.NodeAdd
open X86
open Discv5.NodeAdd.X86_64

open Discv5.OnAddNode (Decompress Verify Target Published RecordAt PointLaw selected routed TableSame)
open Discv5.OnAddNode.X86_64 (atBase NodeSite NodeResult node_entry node_run)

theorem route_run (checked : Equal Discv5.NodeAdd.X86_64.requirements)
    {l : Layout} {wire : ByteArray} {code : Region} {original : NodeAdd.Table} {g : Grants} {s : Cpu} {r : ENRDecode.CheckedRecord}
    {dec : Decompress} {ver : Verify} (v : l.Valid) (target : l.target = .x86_64)
    (text : l.ProtectedText code)
    (site : NodeSite (l.routing wire code) g s) (law : PointLaw dec)
    (ok : selected dec ver wire = some r)
    (raw : RecordAt (atBase s.mem l.record.base) wire)
    (out : Published (atBase s.mem l.output.base) r)
    (same : TableSame (view s) original) :
    Discv5.NodeAdd.X86_64.Entry g s r.record ∧
    ∃ t events, Completed s t events ∧ events.length ≤ Target.x86_64.nodeSteps ∧
    t.regs.rsp = s.regs.rsp + 8#64 ∧ Nonvolatile s t ∧
    platformState t = platformState s ∧ t.ms = none ∧
    (∀ a, (∀ reg ∈ writeRegions s, ¬reg.Contains a) → t.mem.read a = s.mem.read a) ∧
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
  exact node_run checked geometry target site law ok cached published

end Discv5.NodesRecord.X86_64
