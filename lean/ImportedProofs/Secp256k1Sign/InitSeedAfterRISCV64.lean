import ImportedProofs.Secp256k1Sign.InitLeafRISCV64
import ImportedProofs.Secp256k1Sign.InitSeedRISCV64

namespace Discv5.Init.RISCV64.Reseeding

open Crypto.RISCV64 (CPU)
open Discv5.Reseed.RISCV64
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

theorem Return.resume {s t : CPU} {l : LinkLayout}
    {f : Frame} {c : Config} {layout ordinary p which base m plan tr final}
    (h : At f s (site .reseed)) (dst : s.reg 10 = f.stage)
    (r : Return layout ordinary p which base (invoke l f .reseed s) m c plan tr t final)
    (mapped : ∀ i : Fin 32, layout.observed (f.stage + 112 + BitVec.ofNat 64 i.val)) :
    After f .reseed t ∧ octets t.mem (f.stage + 112) 32 = (seed c.entropy).toList := by
  have fixed : Fixed f (invoke l f .reseed s) := h.invoke_fixed
  refine ⟨⟨⟨r.sp.trans fixed.stack,(r.saved (9,16) (by decide) (by decide)).trans fixed.config,
    (r.saved (18,24) (by decide) (by decide)).trans fixed.stage,
    (r.saved (19,32) (by decide) (by decide)).trans fixed.output⟩,r.pc.trans (h.link (l := l))⟩,?_⟩
  have arg : key (invoke l f .reseed s) = f.stage + 112 := by
    rw [← dst]
    simp (config := {decide := true}) [key,invoke,entryState,CPU.put,CPU.reg]
  have digest := r.digest
  rw [arg,physicalDigest_view r.view mapped] at digest
  exact Discv5.IDSign.digest_octets digest

end Discv5.Init.RISCV64.Reseeding
