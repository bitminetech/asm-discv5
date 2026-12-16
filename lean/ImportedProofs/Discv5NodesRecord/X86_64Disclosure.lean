import ImportedProofs.Discv5NodesRecord.X86_64Boundary
import ImportedProofs.Discv5NodesRecord.X86_64Common

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.X86_64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : Cpu} {mode : LinkLayout} {u t : Cpu} {r : ENRDecode.CheckedRecord} {q : Request}


variable {e : Entry l s mode} {f : Entry l t mode} {w : Cpu}

open Discv5.OnAddNode.X86_64 (record_at decoded)

/-- Compare the returned routing decision and the newly reserved action.
    The lookup table itself remains with its owner. -/
def disclosed (e : Entry l s mode) :=
  ((expected e).routing,(expected e).action.map actionView)

theorem RouteFields.decision {b : Cpu} (call : RouteFields d s b r) :
    NodeAdd.reference ((reader s).table l.workspace.base)
      (OnAddNode.routed d.wire r (accepted_key call.selected)) =
      NodeAdd.reference (NodeAdd.X86_64.view b) (NodeAdd.X86_64.decodedRecord b r.record) := by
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

theorem Run.announced {bs : List Copy.X86_64.Observation} {events : List Observation} {ep dist reads cmp rest}
    (run : Run e (.checked d bs events r (.accepted ep dist reads cmp rest)) u) :
    ∃ g b, RouteFields d s b r ∧ NodeAdd.X86_64.Entry g b r.record ∧
      (expected e).routing = NodeAdd.reference (NodeAdd.X86_64.view b) (NodeAdd.X86_64.decodedRecord b r.record) ∧
      (expected e).action.map actionView =
        (announcement l (usedAt l (reader s)) r rest.lookup).map actionView := by
  cases run with
  | checked _ _ _ _ _ _ visit =>
    cases visit with
    | accepted _ _ _ _ _ forward retired =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,choice,last⟩ := retired
      have settled := choice.settled e.valid e.header e.init forward
      have fields := settled.next.route_fields e.valid e.header e.init settled.frame
      obtain ⟨_,entry,_⟩ := last
      obtain ⟨action,outcome,receipt⟩ := settled.result
      exact ⟨_,_,fields,entry,outcome.1.symm.trans fields.decision,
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
      obtain ⟨_,_,a,ea,decisionA,actionA⟩ := left.announced
      obtain ⟨_,_,b,eb,decisionB,actionB⟩ := right.announced
      have agree := routing_public a b same.pc same.table
      have routes := NodeAdd.X86_64.public_reference_agrees ea eb agree
      unfold disclosed
      rw [decisionA,decisionB,routes,actionA,actionB,same.used]

end Discv5.NodesRecord.X86_64
