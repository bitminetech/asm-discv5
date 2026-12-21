import ImportedProofs.Secp256k1Sign.InitSitesX86_64
import ImportedProofs.Secp256k1Sign.InitPaddingX86_64
import ImportedProofs.Secp256k1Sign.InitProgress

namespace Discv5.Init.X86_64

open Discv5.Baseline (Address)
open RecordBuild (stateAt)
open RecordBuild.Change (Same)
open EthLibIdentity.Cryptography.Secp256k1 (Fn Point)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)

set_option maxRecDepth 29000
set_option maxHeartbeats 2100000
attribute [local irreducible] Point.mul nodeId

variable {f : Frame} {s : Cpu} {c : Config} {d : Fn}

theorem config_after_short {m : Arm64.Memory} {p q : Address}
    (h : LimitInput m q p c) : Slice (shortStores m p c) q 152 c.byte := by
  intro i hi
  have ne : q + BitVec.ofNat 64 i ≠ p + 2088 := h.separate i hi 2088 (by decide)
  rw [shortStores,Crypto.ARM64.Imported.read8_write8,if_neg ne]
  exact h.afterIPv6.config i hi

theorem At.reseed_call (h : At f s 116)
    (input : LimitInput (byteView s.mem) f.config f.stage c)
    (prior : Same (stateAt (byteView s.mem) f.stage) (keyed c d)) :
    let t := execute limits s
    At f t (site .reseed) ∧ t.regs.get .rdi = f.stage ∧
    t.regs.get .rsi = f.config + 40 ∧
    (byteView t.mem) = shortStores (byteView s.mem) f.stage c ∧
    Same (stateAt (byteView t.mem) f.stage) (limitFields (keyed c d) c) ∧
    SeedInput (byteView t.mem) (f.stage+112) (f.config+40) c := by
  have res := limits_effect s (c := c) (by rw [h.config,h.stage]; exact input) h.live
  have mem := res.memory
  rw [h.stage] at mem
  have values := padding prior
  refine ⟨⟨⟨res.live,res.direction.trans h.direction,
    (res.kept .rsp (by decide) (by decide) (by decide) (by decide)).trans h.stack,
    (res.kept .rbx (by decide) (by decide) (by decide) (by decide)).trans h.config,
    (res.kept .rbp (by decide) (by decide) (by decide) (by decide)).trans h.stage,
    (res.kept .r12 (by decide) (by decide) (by decide) (by decide)).trans h.output⟩,?_⟩,
    res.dst.trans h.stage,res.entropy.trans (congrArg (· + 40) h.config),mem,?_,?_⟩
  · rw [res.pc,h.pc,BitVec.add_assoc]; rfl
  · rw [mem]; exact values
  · rw [mem]; exact seed_bytes values (config_after_short input)

theorem At.clock (h : At f s 216)
    (config : Slice (byteView s.mem) f.config 152 c.byte) :
    let t := execute timers s
    At f t 240 ∧
    (byteView t.mem) = clockStores (byteView s.mem) f.stage c := by
  obtain ⟨pc,live,df,mem,kept⟩ := clock_effect s (c := c)
    (by rw [h.config];exact config.loaded) h.live
  rw [h.stage] at mem
  refine ⟨⟨⟨live,df.trans h.direction,
    (kept .rsp (by decide)).trans h.stack,
    (kept .rbx (by decide)).trans h.config,
    (kept .rbp (by decide)).trans h.stage,
    (kept .r12 (by decide)).trans h.output⟩,?_⟩,mem⟩
  rw [pc,h.pc,BitVec.add_assoc]; rfl

end Discv5.Init.X86_64
