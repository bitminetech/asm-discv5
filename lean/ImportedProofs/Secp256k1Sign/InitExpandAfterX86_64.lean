import ImportedProofs.Secp256k1Sign.InitLeafX86_64
import ImportedProofs.Secp256k1Sign.InitHashX86_64

namespace Discv5.Init.X86_64.Expand

open X86
open Crypto.X86_64 (byteView)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

theorem Return.resume {s t : Cpu} {l : LinkLayout}
    {f : Frame} {d : Fn} {p tr}
    (h : At f s (site .decompress)) (dst : s.regs.get .rsi = f.sp)
    (r : Return (invoke l f .decompress s) t d p tr) :
    After f .decompress t ∧ Expanded (byteView t.mem) f.sp d := by
  obtain ⟨point,post⟩ := r.post
  have direction := congrArg (fun a => a.2.2.2.2.2) r.run.keeps_platform
  have sp : t.regs.get .rsp = f.sp := by
    have k : t.regs.get .rsp = s.regs.get .rsp - 8#64 + 8#64 := post.sp
    rw [k,h.stack,BitVec.sub_add_cancel]
  refine ⟨⟨⟨post.live,direction.trans h.direction,sp,
    (post.registers 0).trans h.config,(post.registers 1).trans h.stage,
    (post.registers 2).trans h.output⟩,post.pc.trans (pushed l .decompress f s)⟩,?_⟩
  rw [← dst]
  exact r.expanded

end Discv5.Init.X86_64.Expand
