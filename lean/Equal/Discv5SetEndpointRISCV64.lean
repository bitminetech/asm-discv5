import Proofs.Discv5SetEndpointRISCV64Contract

namespace Discv5.SetEndpoint.RISCV64
open Discv5.Baseline

theorem _root_.RISCV64.discv5_set_endpoint.equal : Equal requirements :=
  ⟨reference, abi, memorySafety, termination, concurrency, publicTrace, disclosure, timing, effects⟩

end Discv5.SetEndpoint.RISCV64
