import ImportedProofs.Discv5OnNodes.DecideTable
import ImportedProofs.Discv5NodesRecord.RISCV64Disclosure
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

open OnNodes (decision applyItem revise delivery_ok RoutingAgreement routing_agreement)
open OnAddNode.RISCV64 (NodeResult)

def Applied (e : Entry l p base s linked) (u : Machine) :=
  RoutingAgreement ((reader p u).table l.workspace.base) (applyItem e.request ((reader p s).table l.workspace.base) l.descriptor)

theorem Dropped.applied (h : Dropped l p s u e.request) : Applied e u := by
  have skip : decision (inputAt l (reader p s) e.request) l.descriptor = .omit := by
    rw [decision,h.reference_eq]
    rfl
  change RoutingAgreement ((reader p u).table l.workspace.base)
    (applyItem (inputAt l (reader p s) e.request).request (inputAt l (reader p s) e.request).table l.descriptor)
  rw [OnNodes.apply_ignored skip]
  exact routing_agreement (table_preserved e.valid h.same.routing e.init.ptr).2

def NativeRoute (e : Entry l p base s linked) (u : Machine) :=
  ∃ d : Descriptor l, ∃ r b z events, RouteFields d p base s b r ∧ NodeAdd.RISCV64.Entry p b (childPC base .addNode) r.record ∧
    NodeAdd.RISCV64.Completed (childPC base .addNode) b z events ∧ u.mem = z.mem ∧
    NodeResult p b z r.record (expected e).routing

theorem Run.accepted_route {bs : List Copy.RISCV64.Access} {events : Trace} {ep dist reads cmp rest}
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

end Discv5.NodesRecord.RISCV64
