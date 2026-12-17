import ImportedProofs.Discv5OnNodes.DecideTable
import ImportedProofs.Discv5NodesRecord.X86_64Disclosure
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

open OnNodes (decision applyItem revise delivery_ok RoutingAgreement routing_agreement)
open OnAddNode.X86_64 (NodeResult)

def Applied (e : Entry l s mode) (u : Cpu) :=
  RoutingAgreement ((reader u).table l.workspace.base) (applyItem e.request ((reader s).table l.workspace.base) l.descriptor)

theorem Dropped.applied (h : Dropped l s u e.request) : Applied e u := by
  have skip : decision (inputAt l (reader s) e.request) l.descriptor = .omit := by
    rw [decision,h.reference_eq]
    rfl
  change RoutingAgreement ((reader u).table l.workspace.base)
    (applyItem (inputAt l (reader s) e.request).request (inputAt l (reader s) e.request).table l.descriptor)
  rw [OnNodes.apply_ignored skip]
  exact routing_agreement (table_preserved e.valid h.same.routing e.init.ptr).2

def NativeRoute (e : Entry l s mode) (u : Cpu) :=
  ∃ d : Descriptor l, ∃ g r b z events, RouteFields d s b r ∧ NodeAdd.X86_64.Entry g b r.record ∧
    NodeAdd.X86_64.Completed b z events ∧ u.mem = z.mem ∧
    NodeResult b z r.record (expected e).routing

theorem Run.accepted_route {bs : List Copy.X86_64.Observation} {events : List Observation} {ep dist reads cmp rest}
    (run : Run e (.checked d bs events r (.accepted ep dist reads cmp rest)) u) :
    NativeRoute e u := by
  cases run with
  | checked kind small _ _ _ _ visit =>
    cases visit with
    | accepted _ _ _ _ _ forward retired =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,choice,last⟩ := retired
      have settled := choice.settled e.valid e.header e.init forward
      have fields := settled.next.route_fields e.valid e.header e.init settled.frame
      have done := last.correct settled ((e.list d kind).load small).e e.init forward
      obtain ⟨z,child,mem,result⟩ := done.routing
      exact ⟨d,_,r,_,z,_,fields,last.2.1,child,mem,result⟩

theorem Run.table_cases {history : History l} (run : Run e history u) :
    Applied e u ∨ NativeRoute e u := by
  have result := run.correct.matchesReference
  cases history with
  | bytes | large | rejected => exact .inl (Dropped.applied result)
  | checked d _ _ r rest =>
    cases rest with
    | port | distance | localId => exact .inl (Dropped.applied result)
    | accepted => exact .inr run.accepted_route

end Discv5.NodesRecord.X86_64
