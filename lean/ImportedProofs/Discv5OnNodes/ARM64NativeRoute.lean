import ImportedProofs.Discv5OnNodes.DecideTable
import ImportedProofs.Discv5NodesRecord.ARM64Disclosure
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

open OnNodes (decision applyItem revise delivery_ok RoutingAgreement routing_agreement)
open OnAddNode.ARM64 (NodeResult)

def Applied (e : Entry l s images) (u : State) :=
  RoutingAgreement ((reader u).table l.workspace.base) (applyItem e.request ((reader s).table l.workspace.base) l.descriptor)

theorem Dropped.applied (h : Dropped l s u e.request) : Applied e u := by
  have skip : decision (inputAt l (reader s) e.request) l.descriptor = .omit := by
    rw [decision,h.reference_eq]
    rfl
  change RoutingAgreement ((reader u).table l.workspace.base)
    (applyItem (inputAt l (reader s) e.request).request (inputAt l (reader s) e.request).table l.descriptor)
  rw [OnNodes.apply_ignored skip]
  exact routing_agreement (table_preserved e.valid h.same.routing e.init.ptr).2

def NativeRoute (e : Entry l s images) (u : State) :=
  ∃ d : Descriptor l, ∃ r b z events, RouteFields d s b r ∧ NodeAdd.ARM64.Entry b r.record ∧
    NodeAdd.ARM64.Completed b z events ∧ u.mem = z.mem ∧
    NodeResult b z r.record (expected e).routing

theorem Run.accepted_route {bs : List Copy.ARM64.Observation} {events : List InstructionObservation} {ep dist reads cmp rest}
    (run : Run e (.checked d bs events r (.accepted ep dist reads cmp rest)) u) :
    NativeRoute e u := by
  cases run with
  | checked kind small _ _ _ _ visit =>
    cases visit with
    | accepted _ _ _ _ _ forward retired =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,choice,last⟩ := retired
      have settled := choice.settled e.valid e.header e.init forward
      have fields := settled.next.route_fields e.valid e.init settled.frame
      have done := last.correct settled ((e.list d kind).load small).e e.init forward
      obtain ⟨z,child,mem,result⟩ := done.routing
      exact ⟨d,r,_,z,_,fields,last.2.1,child,mem,result⟩

theorem Run.table_cases {history : History l} (run : Run e history u) :
    Applied e u ∨ NativeRoute e u := by
  have result := run.correct.matchesReference
  cases history with
  | bytes | large | rejected => exact .inl (Dropped.applied result)
  | checked d _ _ r rest =>
    cases rest with
    | port | distance | localId => exact .inl (Dropped.applied result)
    | accepted => exact .inr run.accepted_route

end Discv5.NodesRecord.ARM64
