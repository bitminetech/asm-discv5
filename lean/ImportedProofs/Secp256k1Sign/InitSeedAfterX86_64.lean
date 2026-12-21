import ImportedProofs.Secp256k1Sign.InitLeafX86_64
import ImportedProofs.Secp256k1Sign.InitSeedX86_64

namespace Discv5.Init.X86_64.Reseeding

open X86
open Crypto.X86_64 (byteView)
open Discv5.Reseed.X86_64
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

theorem Return.resume {s t : Cpu} {l : LinkLayout}
    {f : Frame} {c : Config} {base target branch a tr}
    (h : At f s (site .reseed)) (dst : s.regs.get .rdi = f.stage)
    (r : Return base target branch (invoke l f .reseed s) t a c tr) :
    After f .reseed t ∧ octets (byteView t.mem) (f.stage + 112) 32 = (seed c.entropy).toList := by
  obtain ⟨live,pc,stack,bx,bp,out,_⟩ := r.abi
  have direction := congrArg (fun a => a.2.2.2.2.2) r.platform
  change t.regs.get .rsp = s.regs.get .rsp - 8#64 + 8#64 at stack
  rw [h.stack,BitVec.sub_add_cancel] at stack
  refine ⟨⟨⟨live,direction.trans h.direction,stack,bx.trans h.config,bp.trans h.stage,
    out.trans h.output⟩,pc.trans (pushed l .reseed f s)⟩,?_⟩
  rw [← dst]
  exact r.digest

end Discv5.Init.X86_64.Reseeding
