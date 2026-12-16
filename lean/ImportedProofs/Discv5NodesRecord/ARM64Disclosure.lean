import ImportedProofs.Discv5NodesRecord.ARM64Boundary
import ImportedProofs.Discv5NodesRecord.ARM64Common

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.ARM64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : State} {images : Binding} {u t : State} {r : ENRDecode.CheckedRecord} {q : Request}


variable {e : Entry l s images} {f : Entry l t images} {w : State}

open Discv5.OnAddNode.ARM64 (record_at decoded)

/-- Compare the returned routing decision and the newly reserved action.
    The lookup table itself remains with its owner. -/
def disclosed (e : Entry l s images) :=
  ((expected e).routing,(expected e).action.map actionView)

theorem RouteFields.decision {b : State} (call : RouteFields d s b r) :
    NodeAdd.reference ((reader s).table l.workspace.base)
      (OnAddNode.routed d.wire r (accepted_key call.selected)) =
      NodeAdd.reference (NodeAdd.ARM64.view b) (NodeAdd.ARM64.decodedRecord b r.record) := by
  have bytes := (record_at call.raw (OnAddNode.valid_length call.selected).2).2.2.2
  have value := decoded call.published (accepted_key call.selected) bytes
  rw [value,call.table.route]

def announcement (l : Layout) (used : Nat) (r : ENRDecode.CheckedRecord)
    (history : LookupHistory) : Option EmitFound.Record :=
  match history with
  | .absent | .known _ => none
  | .fresh _ _ _ => EmitFound.reference l.actions.size used (NodeAdd.idBytes (decodedId r)) r.record

theorem Receipt.disclosure {history : LookupHistory} {action : Option EmitFound.Record}
    (receipt : Receipt l s r history t action) :
    action.map actionView = (announcement l (usedAt l (reader s)) r history).map actionView := by
  cases history with
  | absent | known =>
    rw [show action = none from receipt.1]
    rfl
  | fresh =>
    obtain ⟨_,_,_,_,encoded,_,_,_,_,eq,_⟩ := receipt
    rw [eq]
    exact encoded.action _ _ _

theorem Run.announced {bs : List Copy.ARM64.Observation} {events : List InstructionObservation} {ep dist reads cmp rest}
    (run : Run e (.checked d bs events r (.accepted ep dist reads cmp rest)) u) :
    ∃ b, RouteFields d s b r ∧ NodeAdd.ARM64.Entry b r.record ∧
      (expected e).routing = NodeAdd.reference (NodeAdd.ARM64.view b) (NodeAdd.ARM64.decodedRecord b r.record) ∧
      (expected e).action.map actionView =
        (announcement l (usedAt l (reader s)) r rest.lookup).map actionView := by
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

theorem Dropped.disclosure (h : Dropped l s u e.request) :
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
      have agree := routing_public a b ea eb same.pc same.table
      have routes := NodeAdd.ARM64.public_reference_agrees ea eb agree
      unfold disclosed
      rw [decisionA,decisionB,routes,actionA,actionB,same.used]

end Discv5.NodesRecord.ARM64
