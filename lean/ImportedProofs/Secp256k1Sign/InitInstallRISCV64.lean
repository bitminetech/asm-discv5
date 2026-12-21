import ImportedProofs.Secp256k1Sign.InitSitesRISCV64
import ImportedProofs.Secp256k1Sign.InitLimitsRISCV64
import ImportedProofs.Secp256k1Sign.InitProgress

namespace Discv5.Init.RISCV64

open Discv5.Baseline (Address)
open RecordBuild (stateAt)
open RecordBuild.Change (Same)
open EthLibIdentity.Cryptography.Secp256k1 (Fn Point)
open Crypto.RISCV64

set_option maxRecDepth 29000
set_option maxHeartbeats 2100000
attribute [local irreducible] Point.mul nodeId

variable {f : Frame} {s : CPU} {c : Config} {d : Fn}

theorem At.reseed_call (h : At f s 106)
    (input : LimitInput s.mem f.config f.stage c)
    (prior : Same (stateAt s.mem f.stage) (keyed c d)) :
    let t := runOps s (limitOps (cap4 c) (cap6 c))
    At f t (site .reseed) ∧ t.reg 10 = f.stage ∧
    t.reg 11 = f.config + 40 ∧
    t.mem = limitStores s.mem f.stage c ∧
    Same (stateAt t.mem f.stage) (limitFields (keyed c d) c) ∧
    SeedInput t.mem (f.stage+112) (f.config+40) c := by
  have res := limits_effect s (c := c) (by rw [h.config,h.stage]; exact input)
  have mem := res.memory
  rw [h.stage] at mem
  have values := store_limits prior c
  refine ⟨⟨⟨
    (res.kept 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.stack,
    (res.kept 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.config,
    (res.kept 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.stage,
    (res.kept 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.output⟩,?_⟩,
    res.dst.trans h.stage,res.entropy.trans (congrArg (· + 40) h.config),mem,?_,?_⟩
  · rw [res.pc,h.pc,BitVec.add_assoc]; rfl
  · rw [mem]; exact values
  · rw [mem]; exact seed_bytes values input.afterFlag.config

theorem At.clock (h : At f s 198)
    (config : Slice s.mem f.config 152 c.byte) :
    let t := afterTimers s
    At f t 214 ∧
    t.mem = clockStores s.mem f.stage c := by
  obtain ⟨pc,mem,kept⟩ := clock_effect s (c := c)
    (by rw [h.config];exact config.loaded)
  rw [h.stage] at mem
  refine ⟨⟨⟨
    (kept 2 (by decide)).trans h.stack,
    (kept 9 (by decide)).trans h.config,
    (kept 18 (by decide)).trans h.stage,
    (kept 19 (by decide)).trans h.output⟩,?_⟩,mem⟩
  rw [pc,h.pc,BitVec.add_assoc]; rfl

end Discv5.Init.RISCV64
