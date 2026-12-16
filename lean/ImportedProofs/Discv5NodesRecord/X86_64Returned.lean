import ImportedProofs.Discv5NodesRecord.X86_64Every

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

variable {e : Entry l s mode} {history : History l}

def expected (e : Entry l s mode) :=
  reference decompressKey verifySignature (inputAt l (reader s) e.request) l.descriptor

/-- An action has either left the entire queue untouched, or is accounted
    for by the actual EmitFound invocation and its surviving bytes. -/
def Accounted (e : Entry l s mode) (t : Cpu) : Prop :=
  ((expected e).action = none ∧ QueueSame l (reader t) (reader s)) ∨
  (∃ (d : Descriptor l) (r : ENRDecode.CheckedRecord) (history : LookupHistory) (action : Option EmitFound.Record),
    OnAddNode.selected decompressKey verifySignature d.wire = some r ∧
    action.map actionView = (expected e).action.map actionView ∧
    Receipt l s r history t action)

structure Returned (e : Entry l s mode) (t : Cpu) : Prop where
  abi : Restored s t
  frame : Outer l s t
  lookup : (rowAt l (reader t)).map lookupView = (expected e).lookup.map lookupView
  bounded : ∀ idx, l.lookupIndex = some idx → peerCount (reader t) l.lookup ≤ 16
  effects : Accounted e t

theorem Dropped.returned (result : Dropped l s t e.request) : Returned e t := by
  have rows : rowAt l (reader t) = rowAt l (reader s) := by
    cases slot : l.lookupIndex with
    | none => simp only [rowAt,slot,Option.map_none]
    | some i => rw [row_present _ slot,row_present _ slot,result.same.lookup e.valid e.init slot]
  have empty : expected e = ignored (inputAt l (reader s) e.request) := result.reference_eq
  exact ⟨result.restored,result.outer,
    (by rw [empty,rows]; rfl),fun _ slot => result.same.limit e.valid e.init slot,
    .inl ⟨by rw [empty]; rfl,fun a hit => result.same a (.inr (.inr hit))⟩⟩

theorem Routed.returned {h : LookupHistory} {events : List NodeAdd.X86_64.Access}
    (result : Routed d s r e.request h u events t) : Returned e t := by
  obtain ⟨action,ok,receipt⟩ := result.result
  exact ⟨result.restored,result.outer,ok.2.1,result.limit,
    .inr ⟨d,r,h,action,result.authenticated,ok.2.2,receipt⟩⟩

theorem Complete.returned (h : Complete e history t) : Returned e t := by
  have result := h.matchesReference
  cases history with
  | bytes | large | rejected => exact Dropped.returned result
  | checked d _ _ r path =>
    change FilterMatch d s r e.request path t at result
    unfold FilterMatch at result
    split at result
    · exact Dropped.returned result
    · obtain ⟨_,routed⟩ := result
      exact routed.returned

theorem Run.returned (h : Run e history t) : Returned e t :=
  h.correct.returned

end Discv5.NodesRecord.X86_64
