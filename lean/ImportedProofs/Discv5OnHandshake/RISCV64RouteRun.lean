import Models.Discv5OnAddNodeRISCV64Result
import ImportedProofs.Discv5OnHandshake.RISCV64RouteNode
import Requirements.Discv5NodeAddRISCV64

noncomputable section

namespace Discv5.OnAddNode.Handshake.RISCV64
open Discv5.OnAddNode.RISCV64 (atBase NodeResult decoded)
open Discv5.Baseline Discv5.NodeAdd
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Access Placement view savedGpr)
open Discv5.NodeAdd.RISCV64

theorem node_run (checked : Equal Discv5.NodeAdd.RISCV64.requirements)
    {l : Layout} {p : Placement} {base : Address} {s : Machine} {r : ENRDecode.CheckedRecord}
    {dec : Decompress} {ver : Verify} (v : l.Valid) (target : l.target = .riscv64)
    (site : NodeSite l p s base) (law : PointLaw dec)
    (ok : selected dec ver l.wire = some r)
    (raw : RecordAt (atBase (view p s) (recordBase s)) l.wire)
    (out : Published (atBase (view p s) (enrBase s)) r) :
    ∃ t events, Completed base s t events ∧ events.length ≤ Target.riscv64.nodeSteps ∧
    t.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr s i) ∧
    Frame p s t ∧
    NodeResult p s t r.record (OnAddNode.reference dec ver (tableView p s) l.wire) := by
  have entry := node_entry v target site law ok raw out
  obtain ⟨size,expected,_⟩ := route_reference ok (tableView p s)
  have bytes := (record_at raw (valid_length ok).2).2.2.2
  have same := decoded out size bytes
  rw [← same] at expected
  have term := checked.termination
  have abi := checked.abi
  have safety := checked.memorySafety
  have result := checked.reference
  simp only [Discv5.NodeAdd.RISCV64.requirements] at term abi safety result
  obtain ⟨t,events,done,bound,_⟩ := term p s base r.record entry
  obtain ⟨_,sp,regs,_⟩ := abi p s base t r.record events entry done
  have frame := (safety p s base t r.record events entry done.1).2.2.1
  refine ⟨t, events, done, bound, sp, regs, frame, ?_⟩
  rw [expected]
  exact result p s base t r.record events entry done

end Discv5.OnAddNode.Handshake.RISCV64
