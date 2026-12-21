import ImportedProofs.Secp256k1Sign.InitFrameRISCV64

namespace Discv5.Init.RISCV64

open Discv5.Baseline (Address)
open Crypto.RISCV64

set_option maxRecDepth 25000
set_option maxHeartbeats 1800000

variable {s : CPU} {f : Frame}

theorem At.key_call (h : At f s 54) :
    let t := evalArgs keyArgs s
    At f t (site .publicKey) ∧ t.mem = s.mem ∧
    t.reg 10 = f.config ∧
    t.reg 11 = f.stage + 32 := by
  obtain ⟨ready,r0,r1⟩ := key_args s
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_⟩
  · exact r0.trans h.config
  · rw [r1,h.stage]

theorem At.copy_call (h : At f s 72) :
    let t := evalArgs copyArgs s
    At f t (site .secret) ∧ t.mem = s.mem ∧
    t.reg 10 = f.stage ∧
    t.reg 11 = f.config ∧
    t.reg 12 = 32 := by
  obtain ⟨ready,r0,r1,r2⟩ := copy_args s
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_,?_⟩
  · exact r0.trans h.stage
  · exact r1.trans h.config
  · exact r2

theorem At.decompress_call (h : At f s 84) (last : s.reg 10 = f.stage + 32) :
    let t := evalArgs decompressArgs s
    At f t (site .decompress) ∧ t.mem = s.mem ∧
    t.reg 10 = f.stage + 32 ∧
    t.reg 11 = f.sp + 112 := by
  obtain ⟨ready,r0,r1⟩ := decompress_args s
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_⟩
  · exact r0.trans last
  · rw [r1,h.stack]

theorem At.hash_call (h : At f s 90) :
    let t := evalArgs hashArgs s
    At f t (site .hash) ∧ t.mem = s.mem ∧
    t.reg 10 = f.sp + 112 ∧
    t.reg 11 = 64 ∧
    t.reg 12 = f.stage + 72 ∧
    t.reg 13 = 1 := by
  obtain ⟨ready,r0,r1,r2,r3⟩ := hash_args s
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_,?_,?_⟩
  · rw [r0,h.stack]
  · exact r1
  · rw [r2,h.stage]
  · exact r3

theorem At.identity_call (h : At f s 214) :
    let t := evalArgs identityArgs s
    At f t (site .identity) ∧ t.mem = s.mem ∧
    t.reg 10 = f.stage ∧
    t.reg 11 = f.pool ∧
    t.reg 12 = 2 ∧
    t.reg 13 = f.pool + 2 ∧
    t.reg 14 = 2 := by
  obtain ⟨ready,r0,r1,r2,r3,r4⟩ := identity_args s
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_,?_,?_,?_⟩
  · exact r0.trans h.stage
  · rw [r1,h.pc,Frame.pool,poolDistance]
    bv_omega
  · exact r2
  · rw [r3,h.pc,Frame.pool,poolDistance]
    bv_omega
  · exact r4

theorem At.public_call (h : At f s 240) :
    let t := evalArgs publicArgs s
    At f t (site .publicEntry) ∧ t.mem = s.mem ∧
    t.reg 10 = f.stage ∧
    t.reg 11 = f.pool + 24 ∧
    t.reg 12 = 9 ∧
    t.reg 13 = f.stage + 32 ∧
    t.reg 14 = 33 := by
  obtain ⟨ready,r0,r1,r2,r3,r4⟩ := public_args s
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_,?_,?_,?_⟩
  · exact r0.trans h.stage
  · rw [r1,h.pc,Frame.pool,poolDistance]
    bv_omega
  · exact r2
  · rw [r3,h.stage]
  · exact r4

theorem At.endpoint_call (h : At f s 264) :
    let t := evalArgs endpointArgs s
    At f t (site .endpoint) ∧ t.mem = s.mem ∧
    t.reg 10 = f.stage ∧
    t.reg 11 = f.config + 80 := by
  obtain ⟨ready,r0,r1⟩ := endpoint_args s
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_⟩
  · exact r0.trans h.stage
  · rw [r1,h.config]

theorem At.build_call (h : At f s 274) :
    let t := evalArgs buildArgs s
    At f t (site .build) ∧ t.mem = s.mem ∧
    t.reg 10 = f.stage := by
  obtain ⟨ready,r0⟩ := build_args s
  refine ⟨h.advance ready (by decide),ready.memory,?_⟩
  · exact r0.trans h.stage

theorem At.publish_call (h : At f s 282) :
    let t := evalArgs publishArgs s
    At f t (site .publish) ∧ t.mem = s.mem ∧
    t.reg 10 = f.output ∧
    t.reg 11 = f.stage ∧
    t.reg 12 = 2096 := by
  obtain ⟨ready,r0,r1,r2⟩ := publish_args s
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_,?_⟩
  · exact r0.trans h.output
  · exact r1.trans h.stage
  · exact r2

theorem At.clear_call (h : At f s 296) (last : s.reg 10 = f.output + 2096) :
    let t := evalArgs clearArgs s
    At f t (site .clear) ∧ t.mem = s.mem ∧
    t.reg 10 = f.output + 2096 ∧
    t.reg 11 = 243296 := by
  obtain ⟨ready,r0,r1⟩ := clear_args s
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_⟩
  · exact r0.trans last
  · exact r1

end Discv5.Init.RISCV64
