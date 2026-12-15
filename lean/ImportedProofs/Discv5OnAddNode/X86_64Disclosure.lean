import ImportedProofs.Discv5OnAddNode.X86_64Pair
import ImportedProofs.Discv5OnAddNode.X86_64Every

namespace Discv5.OnAddNode.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layout} {s : Cpu} {mode : LinkLayout} {t : Cpu}
    {e : Entry l s mode} {f : Entry l t mode}
    {u w : Cpu}

open Discv5.ENRDecode (decompressKey verifySignature)

def decision (l : Layout) (s : Cpu) :=
  reference decompressKey verifySignature (NodeAdd.X86_64.view s) l.wire

private theorem Admitted.decision {g : Grants} {b : Cpu} {r : ENRDecode.CheckedRecord}
    (call : Admitted l g s b r) :
    X86_64.decision l s = NodeAdd.reference (NodeAdd.X86_64.view b) (NodeAdd.X86_64.decodedRecord b r.record) := by
  have ok : OnAddNode.selected decompressKey verifySignature l.wire = some r := call.selected
  obtain ⟨size,expected,_⟩ := route_reference ok (NodeAdd.X86_64.view b)
  have bytes := (record_at call.raw (valid_length ok).2).2.2.2
  have value := decoded call.published size bytes
  rw [← value,call.table.same_reference] at expected
  exact expected

theorem decision_public {ha hb : History} (same : SameInput e f)
    (left : Run e ha u) (right : Run f hb w) :
    decision l s = decision l t := by
  have x := left.correct.result
  have y := right.correct.result
  cases pair_runs same left right with
  | oversized | rejected =>
    exact x.1.trans y.1.symm
  | routed =>
    obtain ⟨_,_,_,_,_,_,_,a,entry,_,_⟩ := x
    obtain ⟨_,_,_,_,_,_,_,b,entry',_,_⟩ := y
    have agree := routing_public a b same.pc same.table
    exact a.decision.trans ((NodeAdd.X86_64.public_reference_agrees entry entry' agree).trans b.decision.symm)

end Discv5.OnAddNode.X86_64
