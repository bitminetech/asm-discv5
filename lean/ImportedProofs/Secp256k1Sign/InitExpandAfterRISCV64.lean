import ImportedProofs.Secp256k1Sign.InitLeafRISCV64
import ImportedProofs.Secp256k1Sign.InitHashRISCV64

namespace Discv5.Init.RISCV64.Expand

open Crypto.RISCV64 (CPU)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

theorem Post.resume {s t : CPU} {l : LinkLayout}
    {f : Frame} {d : Fn}
    (h : At f s (site .decompress)) (dst : s.reg 11 = f.sp + 112)
    (r : Post (invoke l f .decompress s) t d) :
    After f .decompress t ∧ Expanded t.mem (f.sp + 112) d := by
  have fixed : Fixed f (invoke l f .decompress s) := h.invoke_fixed
  refine ⟨⟨⟨r.sp.trans fixed.stack,(r.registers 2).trans fixed.config,
    (r.registers 3).trans fixed.stage,(r.registers 4).trans fixed.output⟩,
    r.pc.trans (h.link (l := l))⟩,?_⟩
  have arg : (invoke l f .decompress s).reg 11 = f.sp + 112 := by
    rw [← dst]
    simp (config := {decide := true}) [invoke,entryState,CPU.put,CPU.reg]
  rw [← arg]
  exact r.expanded

end Discv5.Init.RISCV64.Expand
