import Proofs.Discv5NodeAddRISCV64FitsBodyShape
import Proofs.Discv5NodeAddRISCV64PublicContract

namespace RISCV64.discv5_node_add

open Discv5.Baseline Discv5.NodeAdd.RISCV64

private theorem fits_platform :
    ∀ p s base enr, Entry p s base enr → FitsPlatform p s base :=
  fun _ _ _ _ entry _ frame loans => fits_boundary entry frame loans

private theorem count_platform_for_entry :
    ∀ p s base enr, Entry p s base enr → CountPlatform p s base :=
  fun _ _ _ _ => count_platform

theorem equal : Equal requirements where
  reference := functional_reference fits_platform count_platform_for_entry
  abi := functional_abi fits_platform count_platform_for_entry
  memorySafety := memorySafety_of_certificates
    (functional_safety fits_platform count_platform_for_entry fits_trace_evidence)
  termination := functional_termination fits_platform count_platform_for_entry
  concurrency := concurrency_of_commuting_steps
    (commutation_of_certificates
      (functional_certificates fits_platform count_platform_for_entry fits_trace_evidence))
  publicTrace := publicTrace_from_completed
    (functional_termination fits_platform count_platform_for_entry)
    (completed_public_trace fits_platform count_platform_for_entry)
  disclosure := functional_disclosure fits_platform count_platform_for_entry
  timing := timing_from_completed (completed_public_trace fits_platform count_platform_for_entry)
  effects := effects_of_certificates
    (functional_safety fits_platform count_platform_for_entry fits_trace_evidence)

end RISCV64.discv5_node_add
