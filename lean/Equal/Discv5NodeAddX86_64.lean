import Requirements.Discv5NodeAddX86_64
import Proofs.Discv5NodeAddX86_64PublicContract
import Proofs.Discv5NodeAddX86_64StackProof

namespace X86_64.discv5_node_add
open Discv5.Baseline Discv5.NodeAdd.X86_64

theorem equal : Equal requirements where
  reference := native_reference_equal
  abi := native_abi_equal
  memorySafety := native_memory_safety_equal
  termination := native_termination_equal
  concurrency := native_concurrency_equal
  publicTrace := native_public_trace_equal
  disclosure := native_disclosure_equal
  timing := native_timing_equal
  effects := native_effects_equal

end X86_64.discv5_node_add
