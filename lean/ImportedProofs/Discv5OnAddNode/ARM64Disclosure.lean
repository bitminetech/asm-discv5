import ImportedProofs.Discv5OnAddNode.ARM64Pair
import ImportedProofs.Discv5OnAddNode.ARM64Every

namespace Discv5.OnAddNode.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layout} {s : State} {images : Binding} {t : State}
    {e : Entry l s images} {f : Entry l t images}
    {u w : State}

open Discv5.ENRDecode (decompressKey verifySignature)

def decision (l : Layout) (s : State) :=
  reference decompressKey verifySignature (NodeAdd.ARM64.view s) l.wire

private theorem Admitted.decision {b : State} {r : ENRDecode.CheckedRecord}
    (call : Admitted l s b r) :
    ARM64.decision l s = NodeAdd.reference (NodeAdd.ARM64.view b) (NodeAdd.ARM64.decodedRecord b r.record) := by
  have ok : OnAddNode.selected decompressKey verifySignature l.wire = some r := call.selected
  obtain ⟨size,expected,_⟩ := route_reference ok (NodeAdd.ARM64.view b)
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
    have agree := routing_public a b entry entry' same.pc same.table
    exact a.decision.trans ((NodeAdd.ARM64.public_reference_agrees entry entry' agree).trans b.decision.symm)

end Discv5.OnAddNode.ARM64
