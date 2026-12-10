import Proofs.Discv5SessionPutRISCV64ContractParts

namespace RISCV64.discv5_session_put

open Discv5.SessionPut.RISCV64 Discv5.Baseline

theorem equal : Equal requirements where
  reference := reference_clause
  abi := abi_clause
  memorySafety := memory_clause
  termination := termination_clause
  concurrency := concurrency_clause
  publicTrace := public_clause
  disclosure := disclosure_clause
  timing := timing_clause
  effects := effects_clause

end RISCV64.discv5_session_put
