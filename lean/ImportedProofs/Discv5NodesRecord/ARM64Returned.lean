import ImportedProofs.Discv5NodesRecord.ARM64Every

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

variable {e : Entry l s images} {history : History l}

def expected (e : Entry l s images) :=
  reference decompressKey verifySignature (inputAt l (reader s) e.request) l.descriptor

/-- An action has either left the entire queue untouched, or is accounted
    for by the actual EmitFound invocation and its surviving bytes. -/
def Accounted (e : Entry l s images) (t : State) : Prop :=
  ((expected e).action = none ∧ QueueSame l (reader t) (reader s)) ∨
  (∃ (d : Descriptor l) (r : ENRDecode.CheckedRecord) (history : LookupHistory) (action : Option EmitFound.Record),
    OnAddNode.selected decompressKey verifySignature d.wire = some r ∧
    action.map actionView = (expected e).action.map actionView ∧
    Receipt l s r history t action)

structure Returned (e : Entry l s images) (t : State) : Prop where
  abi : Restored s t
  frame : Outer l s t
  perm : ∀ a, t.mem.perm a = s.mem.perm a
  lookup : (rowAt l (reader t)).map lookupView = (expected e).lookup.map lookupView
  bounded : ∀ idx, l.lookupIndex = some idx → peerCount (reader t) l.lookup ≤ 16
  effects : Accounted e t

theorem Dropped.returned (result : Dropped l s t e.request) : Returned e t := by
  have rows : rowAt l (reader t) = rowAt l (reader s) := by
    cases slot : l.lookupIndex with
    | none => simp only [rowAt,slot,Option.map_none]
    | some i => rw [row_present _ slot,row_present _ slot,result.same.lookup e.valid e.init slot]
  have empty : expected e = ignored (inputAt l (reader s) e.request) := result.reference_eq
  exact ⟨result.restored,result.outer,result.permissions,
    (by rw [empty,rows]; rfl),fun _ slot => result.same.limit e.valid e.init slot,
    .inl ⟨by rw [empty]; rfl,fun a hit => result.same a (.inr (.inr hit))⟩⟩

theorem Routed.returned {h : LookupHistory} {events : List NodeAdd.ARM64.Event}
    (result : Routed d s r e.request h u events t) : Returned e t := by
  obtain ⟨action,ok,receipt⟩ := result.result
  exact ⟨result.restored,result.outer,result.permissions,ok.2.1,result.limit,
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

end Discv5.NodesRecord.ARM64
