import Equal.Discv5CopyX86_64
import Equal.Discv5ENRDecodeX86_64
import Equal.Discv5NodeAddX86_64
import Equal.Discv5ENREndpointX86_64
import Equal.Discv5LogDistanceX86_64
import Equal.Discv5ByteEqualX86_64
import Equal.Discv5CandidateFindX86_64
import Equal.Discv5EmitFoundX86_64
import Equal.Discv5CandidateInsertX86_64
import ImportedProofs.Discv5NodesRecord.X86_64Protection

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

/-- Exact linked calls and the checked callee specifications for this ISA. -/
structure Links : Prop where
  copy : Equal Discv5.Copy.X86_64.requirements
  decode : Equal Discv5.ENRDecode.X86_64.requirements
  route : Equal Discv5.NodeAdd.X86_64.requirements
  enr_endpoint : Equal Discv5.ENREndpoint.X86_64.requirements
  log_distance : Discv5.LogDistance.X86_64.EqualStatement
  equal : Discv5.Requirements.ByteEqual.X86_64.Expected
  candidate_find : Equal Discv5.CandidateFind.X86_64.requirements
  emit_found : Equal Discv5.EmitFound.X86_64.requirements
  candidate_insert : Equal Discv5.CandidateInsert.X86_64.requirements
  allCalls : ∀ site : Site, callSiteMatches site = true

theorem links : Links :=
  ⟨_root_.X86_64.discv5_copy.equal, _root_.X86_64.discv5_enr_decode.equal,
    _root_.X86_64.discv5_node_add.equal,
    _root_.X86_64.discv5_enr_endpoint.equal,
    _root_.X86_64.discv5_log_distance.equal,
    _root_.X86_64.discv5_equal.equal,
    _root_.X86_64.discv5_candidate_find.equal,
    _root_.X86_64.discv5_emit_found.equal,
    _root_.X86_64.discv5_candidate_insert.equal,
    every_call_site_exact⟩

/-- The length calculation uses BSR on RCX. The request scan zero
    extends a 16-bit distance into R8D. Neither instruction changes
    external state. The wrapper grants cover the two-byte load. -/
def ordinary (i : Instr) : Bool :=
  match i.op with
  | .bitcnt .bsr .q .r14 (.reg .rcx false) => i.len == 4
  | .movx .zero .d .w .r8 (.mem _) => i.len == 4
  | op => NodeAdd.X86_64.platformOrdinary op && NodeAdd.X86_64.accessSupported op

def LocalOnly : Prop :=
  ∀ i ∈ instructions, ordinary i = true

theorem local_only : LocalOnly :=
  List.all_eq_true.mp (show instructions.all ordinary = true by decide +kernel)

end Discv5.NodesRecord.X86_64
