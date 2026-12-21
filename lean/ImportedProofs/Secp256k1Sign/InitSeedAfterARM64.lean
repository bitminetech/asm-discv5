import ImportedProofs.Secp256k1Sign.InitLeafARM64
import ImportedProofs.Secp256k1Sign.InitSeedARM64

namespace Discv5.Init.ARM64.Reseeding

open Arm64
open Discv5.Reseed.ARM64
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

theorem Return.resume {s t : State} {l : LinkLayout}
    {f : Frame} {c : Config} {base target branch tr}
    (h : At f s (site .reseed)) (dst : s.readReg64 .x0 = f.stage)
    (r : Return base target branch (invoke l f .reseed s) t c tr) :
    After f .reseed t ∧ octets t.mem (f.stage + 112) 32 = (seed c.entropy).toList := by
  refine ⟨⟨⟨r.running,r.abi.stack.trans h.stack,
    (congrFun r.abi.nonvolatile 1).trans h.config,(congrFun r.abi.nonvolatile 2).trans h.stage,
    (congrFun r.abi.nonvolatile 3).trans h.output⟩,r.pc.trans (h.link (l := l))⟩,?_⟩
  rw [← dst]
  exact r.digest

end Discv5.Init.ARM64.Reseeding
