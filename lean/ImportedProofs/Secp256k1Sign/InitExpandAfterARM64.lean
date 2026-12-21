import ImportedProofs.Secp256k1Sign.InitLeafARM64
import ImportedProofs.Secp256k1Sign.InitHashARM64

namespace Discv5.Init.ARM64.Expand

open Arm64
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

theorem Return.resume {s t : State} {l : LinkLayout}
    {f : Frame} {d : Fn} {p tr}
    (h : At f s (site .decompress)) (dst : s.readReg64 .x1 = f.sp)
    (r : Return (invoke l f .decompress s) t d p tr) :
    After f .decompress t ∧ Expanded t.mem f.sp d := by
  refine ⟨⟨⟨r.post.running,r.post.stackRestored.trans h.stack,
    (r.post.preserved 2).trans h.config,(r.post.preserved 3).trans h.stage,
    (r.post.preserved 4).trans h.output⟩,r.post.continuation.trans (h.link (l := l))⟩,?_⟩
  rw [← dst]
  exact r.expanded

end Discv5.Init.ARM64.Expand
