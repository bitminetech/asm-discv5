import ImportedProofs.Discv5NodesRecord.RISCV64Every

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

variable {e : Entry l p base s linked} {history : History l}

def expected (e : Entry l p base s linked) :=
  reference decompressKey verifySignature (inputAt l (reader p s) e.request) l.descriptor

/-- An action has either left the entire queue untouched, or is accounted
    for by the actual EmitFound invocation and its surviving bytes. -/
def Accounted (e : Entry l p base s linked) (t : Machine) : Prop :=
  ((expected e).action = none ∧ QueueSame l (reader p t) (reader p s)) ∨
  (∃ (d : Descriptor l) (r : ENRDecode.CheckedRecord) (history : LookupHistory) (action : Option EmitFound.Record),
    OnAddNode.selected decompressKey verifySignature d.wire = some r ∧
    action.map actionView = (expected e).action.map actionView ∧
    Receipt l p base s r history t action)

structure Returned (e : Entry l p base s linked) (t : Machine) : Prop where
  abi : Restored p s t
  frame : Outer l p s t
  lookup : (rowAt l (reader p t)).map lookupView = (expected e).lookup.map lookupView
  bounded : ∀ idx, l.lookupIndex = some idx → peerCount (reader p t) l.lookup ≤ 16
  effects : Accounted e t

theorem Dropped.returned (result : Dropped l p s t e.request) : Returned e t := by
  have rows : rowAt l (reader p t) = rowAt l (reader p s) := by
    cases slot : l.lookupIndex with
    | none => simp only [rowAt,slot,Option.map_none]
    | some i => rw [row_present _ slot,row_present _ slot,result.same.lookup e.valid e.init slot]
  have empty : expected e = ignored (inputAt l (reader p s) e.request) := result.reference_eq
  exact ⟨result.restored,result.outer,
    (by rw [empty,rows]; rfl),fun _ slot => result.same.limit e.valid e.init slot,
    .inl ⟨by rw [empty]; rfl,fun a hit => result.same a (.inr (.inr hit))⟩⟩

theorem Routed.returned {h : LookupHistory} {events : List Access}
    (result : Routed d p base s r e.request h u events t) : Returned e t := by
  obtain ⟨action,ok,receipt⟩ := result.result
  exact ⟨result.restored,result.outer,ok.2.1,result.limit,
    .inr ⟨d,r,h,action,result.authenticated,ok.2.2,receipt⟩⟩

theorem Complete.returned (h : Complete e history t) : Returned e t := by
  have result := h.matchesReference
  cases history with
  | bytes | large | rejected => exact Dropped.returned result
  | checked d _ _ r path =>
    change FilterMatch d p base s r e.request path t at result
    unfold FilterMatch at result
    split at result
    · exact Dropped.returned result
    · obtain ⟨_,routed⟩ := result
      exact routed.returned

theorem Run.returned (h : Run e history t) : Returned e t :=
  h.correct.returned

end Discv5.NodesRecord.RISCV64
