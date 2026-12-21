import ImportedProofs.Secp256k1Sign.InitSitesARM64
import ImportedProofs.Secp256k1Sign.InitLimitsARM64
import ImportedProofs.Secp256k1Sign.InitProgress

namespace Discv5.Init.ARM64

open Discv5.Baseline (Address)
open RecordBuild (stateAt)
open RecordBuild.Change (Same)
open EthLibIdentity.Cryptography.Secp256k1 (Fn Point)
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 29000
set_option maxHeartbeats 2100000
attribute [local irreducible] Point.mul nodeId

variable {f : Frame} {s : State} {c : Config} {d : Fn}

theorem At.reseed_call (h : At f s 124)
    (input : LimitInput s.mem f.config f.stage c)
    (prior : Same (stateAt s.mem f.stage) (keyed c d))
    (access : Access s.mem f.config f.stage) :
    let t := runDecoded limits s
    At f t (site .reseed) ∧ t.readReg64 .x0 = f.stage ∧
    t.readReg64 .x1 = f.config + 40 ∧
    t.mem = limitStores s.mem f.stage c ∧
    Same (stateAt t.mem f.stage) (limitFields (keyed c d) c) ∧
    SeedInput t.mem (f.stage+112) (f.config+40) c := by
  have res := limits_effect s (c := c) (by rw [h.config,h.stage]; exact input) (by rw [h.config,h.stage]; exact access)
  have mem := res.memory
  rw [h.stage] at mem
  have values := store_limits prior c
  refine ⟨⟨⟨res.live.trans h.live,
    res.stack.trans h.stack,
    (res.kept 19 (by decide)).trans h.config,
    (res.kept 20 (by decide)).trans h.stage,
    (res.kept 21 (by decide)).trans h.output⟩,?_⟩,
    res.dst.trans h.stage,res.entropy.trans (congrArg (· + 40) h.config),mem,?_,?_⟩
  · rw [res.pc,h.pc,BitVec.add_assoc]; rfl
  · rw [mem]; exact values
  · rw [mem]; exact seed_bytes values input.afterFlag.config

theorem At.clock (h : At f s 208)
    (config : Slice s.mem f.config 152 c.byte)
    (access : Access s.mem f.config f.stage) :
    let t := runDecoded timers s
    At f t 224 ∧
    t.mem = clockStores s.mem f.stage c := by
  obtain ⟨pc,live,stack,mem,kept⟩ := clock_effect s (c := c)
    (by rw [h.config];exact config.loaded)
    (by rw [h.config];exact access.read 72 (by decide))
    (by rw [h.stage];exact access.write 152 (by decide))
    (by rw [h.stage,canWrite_write64];exact access.write 160 (by decide))
  rw [h.stage] at mem
  refine ⟨⟨⟨live.trans h.live,
    stack.trans h.stack,
    (kept 19 (by decide)).trans h.config,
    (kept 20 (by decide)).trans h.stage,
    (kept 21 (by decide)).trans h.output⟩,?_⟩,mem⟩
  rw [pc,h.pc,BitVec.add_assoc]; rfl

end Discv5.Init.ARM64
