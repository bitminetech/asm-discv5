import Proofs.Discv5SessionPutX86_64ContractParts
import Proofs.Discv5SessionPutX86_64StackJoin

namespace X86_64.discv5_session_put
open Discv5.Baseline
open Discv5.SessionPut.ExpectedX86_64
open Discv5.SessionPut.X86_64

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem equal : Equal requirements where
  reference := expected_reference
  abi := expected_abi
  memorySafety := by
    intro a g h stop s t events entry done
    have facts := expected_completed entry done
    refine ⟨facts.2.1, facts.2.2.2.2.2.1, ?_⟩
    intro u before run away
    exact entry_stack_prefix entry run away
  termination := expected_termination_clause
  concurrency := expected_concurrency
  publicTrace := expected_publicTrace
  disclosure := expected_disclosure
  timing := expected_timing
  effects := expected_effects
end X86_64.discv5_session_put
