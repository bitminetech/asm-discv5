import ImportedProofs.Discv5NodesRecord.RISCV64Boundary
import ImportedProofs.Discv5NodesRecord.RISCV64Common

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {u t : Machine} {r : ENRDecode.CheckedRecord} {q : Request}


variable {e : Entry l p base s linked} {f : Entry l p base t linked} {w : Machine}

open Discv5.OnAddNode.RISCV64 (record_at decoded)

/-- Compare the returned routing decision and the newly reserved action.
    The lookup table itself remains with its owner. -/
def disclosed (e : Entry l p base s linked) :=
  ((expected e).routing,(expected e).action.map actionView)

theorem RouteFields.decision {b : Machine} (call : RouteFields d p base s b r) :
    NodeAdd.reference ((reader p s).table l.workspace.base)
      (OnAddNode.routed d.wire r (accepted_key call.selected)) =
      NodeAdd.reference (NodeAdd.RISCV64.tableView p b) (NodeAdd.RISCV64.decodedRecord p b r.record) := by
  have bytes := (record_at call.raw (OnAddNode.valid_length call.selected).2).2.2.2
  have value := decoded call.published (accepted_key call.selected) bytes
  rw [value,call.table.route]

def announcement (l : Layout) (used : Nat) (r : ENRDecode.CheckedRecord)
    (history : LookupHistory) : Option EmitFound.Record :=
  match history with
  | .absent | .known _ => none
  | .fresh _ _ _ => EmitFound.reference l.actions.size used (NodeAdd.idBytes (decodedId r)) r.record

theorem Receipt.disclosure {history : LookupHistory} {action : Option EmitFound.Record}
    (receipt : Receipt l p base s r history t action) :
    action.map actionView = (announcement l (usedAt l (reader p s)) r history).map actionView := by
  cases history with
  | absent | known =>
    rw [show action = none from receipt.1]
    rfl
  | fresh =>
    obtain ⟨_,_,_,_,encoded,_,_,_,_,eq,_⟩ := receipt
    rw [eq]
    exact encoded.action _ _ _

theorem Run.announced {bs : List Copy.RISCV64.Access} {events : Trace} {ep dist reads cmp rest}
    (run : Run e (.checked d bs events r (.accepted ep dist reads cmp rest)) u) :
    ∃ b, RouteFields d p base s b r ∧ NodeAdd.RISCV64.Entry p b (childPC base .addNode) r.record ∧
      (expected e).routing = NodeAdd.reference (NodeAdd.RISCV64.tableView p b) (NodeAdd.RISCV64.decodedRecord p b r.record) ∧
      (expected e).action.map actionView =
        (announcement l (usedAt l (reader p s)) r rest.lookup).map actionView := by
  cases run with
  | checked _ _ _ _ _ _ visit =>
    cases visit with
    | accepted _ _ _ _ _ forward retired =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,choice,last⟩ := retired
      have settled := choice.settled e.valid e.header e.init forward
      have fields := settled.next.route_fields e.valid e.init settled.frame
      obtain ⟨_,entry,_⟩ := last
      obtain ⟨action,outcome,receipt⟩ := settled.result
      exact ⟨_,fields,entry,outcome.1.symm.trans fields.decision,
        outcome.2.2.symm.trans receipt.disclosure⟩

theorem Dropped.disclosure (h : Dropped l p s u e.request) :
    disclosed e = (.omit,none) := by
  unfold disclosed expected
  rw [h.reference_eq]
  rfl

theorem disclosure {ha hb : History l} (same : SameInput e f)
    (left : Run e ha u) (right : Run f hb w) : disclosed e = disclosed f := by
  have x := left.correct.matchesReference
  have y := right.correct.matchesReference
  cases pair_runs same left right with
  | bytes | large | rejected =>
    exact (Dropped.disclosure (e := e) x).trans (Dropped.disclosure (e := f) y).symm
  | checked _ _ _ _ _ _ r rest =>
    cases rest with
    | port | distance | localId =>
      exact (Dropped.disclosure (e := e) x).trans (Dropped.disclosure (e := f) y).symm
    | accepted =>
      obtain ⟨_,a,ea,decisionA,actionA⟩ := left.announced
      obtain ⟨_,b,eb,decisionB,actionB⟩ := right.announced
      have agree := routing_public a b same.table
      have routes := NodeAdd.RISCV64.public_reference_agrees agree
      unfold disclosed
      rw [decisionA,decisionB,routes,actionA,actionB,same.used]

end Discv5.NodesRecord.RISCV64
