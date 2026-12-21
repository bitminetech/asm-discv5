import ImportedProofs.Secp256k1Sign.InitLeafRISCV64
import ImportedProofs.Secp256k1Sign.InitRunsRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 (CPU)
open Discv5.Reseed.RISCV64 (VirtualState)

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

variable {s t : CPU} {l : LinkLayout} {f : Frame} {e : Edge}

theorem entry_after {layout m n p base} {tr}
    (h : At f s (site e))
    (before : VirtualState layout m (invoke l f e s))
    (after : VirtualState layout n t)
    (entry : EntrySet.RISCV64.Entry p m base)
    (run : EntrySet.RISCV64.Completed base m n tr) : After f e t := by
  obtain ⟨pc,stack,regs⟩ :=
    _root_.RISCV64.discv5_entry_set.equal.abi p m base n tr entry run
  exact resume h before after pc stack (regs 2 (by decide)) (regs 3 (by decide)) (regs 4 (by decide))

theorem endpoint_after {layout m n p base} {tr}
    (h : At f s (site .endpoint))
    (before : VirtualState layout m (invoke l f .endpoint s))
    (after : VirtualState layout n t)
    (entry : SetEndpoint.RISCV64.Entry p m base)
    (run : SetEndpoint.RISCV64.Completed p base m n tr) : After f .endpoint t := by
  obtain ⟨pc,stack,regs⟩ :=
    _root_.RISCV64.discv5_set_endpoint.equal.abi p m base n tr entry run
  exact resume h before after pc stack (regs 2 (by decide)) (regs 3 (by decide)) (regs 4 (by decide))

end Discv5.Init.RISCV64
