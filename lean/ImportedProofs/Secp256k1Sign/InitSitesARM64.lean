import ImportedProofs.Secp256k1Sign.InitFrameARM64

namespace Discv5.Init.ARM64

open Discv5.Baseline (Address)
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 25000
set_option maxHeartbeats 1800000

variable {s : State} {f : Frame}

theorem At.key_call (h : At f s 56) :
    let t := runDecoded keyArgs s
    At f t (site .publicKey) ∧ t.mem = s.mem ∧
    t.readReg64 .x0 = f.config ∧
    t.readReg64 .x1 = f.stage + 32 := by
  obtain ⟨ready,r0,r1⟩ := key_args s
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_⟩
  · exact r0.trans h.config
  · rw [r1,h.stage]

theorem At.copy_call (h : At f s 80) :
    let t := runDecoded copyArgs s
    At f t (site .secret) ∧ t.mem = s.mem ∧
    t.readReg64 .x0 = f.stage ∧
    t.readReg64 .x1 = f.config ∧
    t.readReg64 .x2 = 32 := by
  obtain ⟨ready,r0,r1,r2⟩ := copy_args s
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_,?_⟩
  · exact r0.trans h.stage
  · exact r1.trans h.config
  · exact r2

theorem At.decompress_call (h : At f s 96) (last : s.readReg64 .x0 = f.stage + 32) :
    let t := runDecoded decompressArgs s
    At f t (site .decompress) ∧ t.mem = s.mem ∧
    t.readReg64 .x0 = f.stage + 32 ∧
    t.readReg64 .x1 = f.sp := by
  obtain ⟨ready,r0,r1⟩ := decompress_args s
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_⟩
  · exact r0.trans last
  · exact r1.trans h.stack

theorem At.hash_call (h : At f s 104) :
    let t := runDecoded hashArgs s
    At f t (site .hash) ∧ t.mem = s.mem ∧
    t.readReg64 .x0 = f.sp ∧
    t.readReg64 .x1 = 64 ∧
    t.readReg64 .x2 = f.stage + 72 ∧
    t.readReg64 .x3 = 1 := by
  obtain ⟨ready,r0,r1,r2,r3⟩ := hash_args s
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_,?_,?_⟩
  · exact r0.trans h.stack
  · exact r1
  · rw [r2,h.stage]
  · exact r3

theorem At.identity_call (h : At f s 224) :
    let t := runDecoded identityArgs s
    At f t (site .identity) ∧ t.mem = s.mem ∧
    t.readReg64 .x0 = f.stage ∧
    t.readReg64 .x1 = f.pool ∧
    t.readReg64 .x2 = 2 ∧
    t.readReg64 .x3 = f.pool + 2 ∧
    t.readReg64 .x4 = 2 := by
  obtain ⟨ready,r0,r1,r2,r3,r4⟩ := identity_args s
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_,?_,?_,?_⟩
  · exact r0.trans h.stage
  · rw [r1,h.pc,Frame.pool,poolDistance]
    bv_omega
  · exact r2
  · rw [r3,h.pc,Frame.pool,poolDistance]
    bv_omega
  · exact r4

theorem At.public_call (h : At f s 248) :
    let t := runDecoded publicArgs s
    At f t (site .publicEntry) ∧ t.mem = s.mem ∧
    t.readReg64 .x0 = f.stage ∧
    t.readReg64 .x1 = f.pool + 24 ∧
    t.readReg64 .x2 = 9 ∧
    t.readReg64 .x3 = f.stage + 32 ∧
    t.readReg64 .x4 = 33 := by
  obtain ⟨ready,r0,r1,r2,r3,r4⟩ := public_args s
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_,?_,?_,?_⟩
  · exact r0.trans h.stage
  · rw [r1,h.pc,Frame.pool,poolDistance]
    bv_omega
  · exact r2
  · rw [r3,h.stage]
  · exact r4

theorem At.endpoint_call (h : At f s 272) :
    let t := runDecoded endpointArgs s
    At f t (site .endpoint) ∧ t.mem = s.mem ∧
    t.readReg64 .x0 = f.stage ∧
    t.readReg64 .x1 = f.config + 80 := by
  obtain ⟨ready,r0,r1⟩ := endpoint_args s
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_⟩
  · exact r0.trans h.stage
  · rw [r1,h.config]

theorem At.build_call (h : At f s 284) :
    let t := runDecoded buildArgs s
    At f t (site .build) ∧ t.mem = s.mem ∧
    t.readReg64 .x0 = f.stage := by
  obtain ⟨ready,r0⟩ := build_args s
  refine ⟨h.advance ready (by decide),ready.memory,?_⟩
  · exact r0.trans h.stage

theorem At.publish_call (h : At f s 296) :
    let t := runDecoded publishArgs s
    At f t (site .publish) ∧ t.mem = s.mem ∧
    t.readReg64 .x0 = f.output ∧
    t.readReg64 .x1 = f.stage ∧
    t.readReg64 .x2 = 2096 := by
  obtain ⟨ready,r0,r1,r2⟩ := publish_args s
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_,?_⟩
  · exact r0.trans h.output
  · exact r1.trans h.stage
  · exact r2

theorem At.clear_call (h : At f s 312) (last : s.readReg64 .x0 = f.output + 2096) :
    let t := runDecoded clearArgs s
    At f t (site .clear) ∧ t.mem = s.mem ∧
    t.readReg64 .x0 = f.output + 2096 ∧
    t.readReg64 .x1 = 243296 := by
  obtain ⟨ready,r0,r1⟩ := clear_args s
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_⟩
  · exact r0.trans last
  · exact r1

end Discv5.Init.ARM64
