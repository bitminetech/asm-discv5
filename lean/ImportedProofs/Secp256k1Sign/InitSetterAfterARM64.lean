import ImportedProofs.Secp256k1Sign.InitLeafARM64
import ImportedProofs.Secp256k1Sign.InitRunsARM64

namespace Discv5.Init.ARM64

open Arm64

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

variable {s t : State} {l : LinkLayout} {f : Frame} {e : Edge}

theorem entry_after {tr}
    (h : At f s (site e))
    (entry : EntrySet.ARM64.Entry (invoke l f e s))
    (run : EntrySet.ARM64.Completed (invoke l f e s) t tr) : After f e t := by
  obtain ⟨live,pc,stack,regs⟩ :=
    _root_.ARM64.discv5_entry_set.equal.abi _ t tr entry run
  exact ⟨⟨live,stack.trans h.stack,(regs 19 (by decide) (by decide)).trans h.config,
    (regs 20 (by decide) (by decide)).trans h.stage,(regs 21 (by decide) (by decide)).trans h.output⟩,
    pc.trans (h.link (l := l))⟩

theorem endpoint_after {tr}
    (h : At f s (site .endpoint))
    (entry : SetEndpoint.ARM64.Entry (invoke l f .endpoint s))
    (run : SetEndpoint.ARM64.Completed (invoke l f .endpoint s) t tr) : After f .endpoint t := by
  obtain ⟨live,pc,stack,regs,_⟩ :=
    _root_.ARM64.discv5_set_endpoint.equal.abi _ t tr entry run
  exact ⟨⟨live,stack.trans h.stack,(regs 19 (by decide) (by decide)).trans h.config,
    (regs 20 (by decide) (by decide)).trans h.stage,(regs 21 (by decide) (by decide)).trans h.output⟩,
    pc.trans (h.link (l := l))⟩

end Discv5.Init.ARM64
