import Equal.Discv5CopyRISCV64
import Equal.Discv5ENRDecodeRISCV64
import Equal.Discv5NodeAddRISCV64
import Equal.Discv5ENREndpointRISCV64
import Equal.Discv5LogDistanceRISCV64
import Equal.Discv5ByteEqualRISCV64
import Equal.Discv5CandidateFindRISCV64
import Equal.Discv5EmitFoundRISCV64
import Equal.Discv5CandidateInsertRISCV64
import ImportedProofs.Discv5NodesRecord.RISCV64Protection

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

/-- Exact linked calls and the checked callee specifications for this ISA. -/
structure Links : Prop where
  copy : Equal Discv5.Copy.RISCV64.requirements
  decode : Equal Discv5.ENRDecode.RISCV64.requirements
  route : Equal Discv5.NodeAdd.RISCV64.requirements
  enr_endpoint : Equal Discv5.ENREndpoint.RISCV64.requirements
  log_distance : Discv5.LogDistance.RISCV64.EqualStatement
  equal : Discv5.Requirements.ByteEqual.RISCV64.Expected
  candidate_find : Equal Discv5.CandidateFind.RISCV64.requirements
  emit_found : Equal Discv5.EmitFound.RISCV64.requirements
  candidate_insert : Equal Discv5.CandidateInsert.RISCV64.requirements
  allCalls : ∀ site ∈ sites, callSiteMatches site = true

theorem links : Links :=
  ⟨_root_.RISCV64.discv5_copy.equal, _root_.RISCV64.discv5_enr_decode.equal,
    _root_.RISCV64.discv5_node_add.equal,
    _root_.RISCV64.discv5_enr_endpoint.equal,
    _root_.RISCV64.discv5_log_distance.equal,
    _root_.RISCV64.discv5_equal.equal,
    _root_.RISCV64.discv5_candidate_find.equal,
    _root_.RISCV64.discv5_emit_found.equal,
    _root_.RISCV64.discv5_candidate_insert.equal,
    fun _ h => every_call_site_exact h⟩

def ordinary : instruction → Bool
  | .UTYPE _ | .ITYPE _ | .RTYPE _ | .SHIFTIOP _ | .LOAD _ | .STORE _
  | .BTYPE _ | .JAL _ | .JALR _ => true
  | _ => false

def LocalOnly : Prop :=
  ∀ site ∈ sites, ordinary site.scalar = true ∧
    execute site.instr = Discv5.NodeFind.RISCV64.executeScalar site.scalar

theorem local_only : LocalOnly := by
  have audit : sites.all (fun site => ordinary site.scalar) = true := by decide +kernel
  exact fun site h => ⟨List.all_eq_true.mp audit site h,scalar_of_site h⟩

end Discv5.NodesRecord.RISCV64
