import Equal.Discv5CopyARM64
import Equal.Discv5ENRDecodeARM64
import Equal.Discv5NodeAddARM64
import Equal.Discv5ENREndpointARM64
import Equal.Discv5LogDistanceARM64
import Equal.Discv5ByteEqualARM64
import Equal.Discv5CandidateFindARM64
import Equal.Discv5EmitFoundARM64
import Equal.Discv5CandidateInsertARM64
import ImportedProofs.Discv5NodesRecord.ARM64Protection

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

/-- Exact linked calls and the checked callee specifications for this ISA. -/
structure Links : Prop where
  copy : Equal Discv5.Copy.ARM64.requirements
  decode : Equal Discv5.ENRDecode.ARM64.requirements
  route : Equal Discv5.NodeAdd.ARM64.requirements
  enr_endpoint : Equal Discv5.ENREndpoint.ARM64.requirements
  log_distance : Discv5.LogDistance.ARM64.EqualStatement
  equal : Discv5.Requirements.ByteEqual.ARM64.Expected
  candidate_find : Equal Discv5.CandidateFind.ARM64.requirements
  emit_found : Equal Discv5.EmitFound.ARM64.requirements
  candidate_insert : Equal Discv5.CandidateInsert.ARM64.requirements
  allCalls : ∀ i : Site, linkedCall i = true
  targets : ∀ base, ∀ {i callee delta}, (i,callee,delta) ∈ callSites →
    instructions[i.val]! = .bl delta ∧ childAt i = some callee ∧ sitePC base i+delta = childPC base callee

theorem links : Links :=
  ⟨_root_.ARM64.discv5_copy.equal, _root_.ARM64.discv5_enr_decode.equal,
    _root_.ARM64.discv5_node_add.equal,
    _root_.ARM64.discv5_enr_endpoint.equal,
    _root_.ARM64.discv5_log_distance.equal,
    _root_.ARM64.discv5_equal.equal,
    _root_.ARM64.discv5_candidate_find.equal,
    _root_.ARM64.discv5_emit_found.equal,
    _root_.ARM64.discv5_candidate_insert.equal,
    every_call_linked,call_destination⟩

def LocalOnly : Prop :=
  ∀ i ∈ instructions, Discv5.NodeFind.ARM64.hasLocalEffectsOnly i = true

theorem local_only : LocalOnly :=
  List.all_eq_true.mp (show instructions.all Discv5.NodeFind.ARM64.hasLocalEffectsOnly = true by decide +kernel)

end Discv5.NodesRecord.ARM64
