import ImportedProofs.Discv5OnAddNode.RISCV64Pair
import ImportedProofs.Discv5OnAddNode.RISCV64Every

namespace Discv5.OnAddNode.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layout} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {t : Machine}
    {e : Entry l p base s linked} {f : Entry l p base t linked}
    {u w : Machine}

open Discv5.ENRDecode (decompressKey verifySignature)

def decision (l : Layout) (p : Placement) (s : Machine) :=
  reference decompressKey verifySignature (NodeAdd.RISCV64.tableView p s) l.wire

private theorem Admitted.decision {b : Machine} {r : ENRDecode.CheckedRecord}
    (call : Admitted l p base s b r) :
    RISCV64.decision l p s = NodeAdd.reference (NodeAdd.RISCV64.tableView p b) (NodeAdd.RISCV64.decodedRecord p b r.record) := by
  have ok : OnAddNode.selected decompressKey verifySignature l.wire = some r := call.selected
  obtain ⟨size,expected,_⟩ := route_reference ok (NodeAdd.RISCV64.tableView p b)
  have bytes := (record_at call.raw (valid_length ok).2).2.2.2
  have value := decoded call.published size bytes
  rw [← value,call.table.same_reference] at expected
  exact expected

theorem decision_public {ha hb : History} (same : SameInput e f)
    (left : Run e ha u) (right : Run f hb w) :
    decision l p s = decision l p t := by
  have x := left.correct.result
  have y := right.correct.result
  cases pair_runs same left right with
  | oversized | rejected =>
    exact x.1.trans y.1.symm
  | routed =>
    obtain ⟨_,_,_,_,_,_,_,a,entry,_,_⟩ := x
    obtain ⟨_,_,_,_,_,_,_,b,entry',_,_⟩ := y
    have agree := routing_public a b same.table
    exact a.decision.trans ((NodeAdd.RISCV64.public_reference_agrees agree).trans b.decision.symm)

end Discv5.OnAddNode.RISCV64
