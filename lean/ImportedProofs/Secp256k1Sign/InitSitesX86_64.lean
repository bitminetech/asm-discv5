import ImportedProofs.Secp256k1Sign.InitFrameX86_64

namespace Discv5.Init.X86_64

open Discv5.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 25000
set_option maxHeartbeats 1800000

variable {s : Cpu} {f : Frame}

theorem At.key_call (h : At f s 41) :
    let t := execute keyArgs s
    At f t (site .publicKey) ∧ t.mem = s.mem ∧
    t.regs.get .rdi = f.config ∧
    t.regs.get .rsi = f.stage + 32 := by
  obtain ⟨ready,r0,r1⟩ := key_args s h.live
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_⟩
  · exact r0.trans h.config
  · rw [r1,h.stage]

theorem At.copy_call (h : At f s 67) :
    let t := execute copyArgs s
    At f t (site .secret) ∧ t.mem = s.mem ∧
    t.regs.get .rdi = f.stage ∧
    t.regs.get .rsi = f.config ∧
    t.regs.get .rdx = 32 := by
  obtain ⟨ready,r0,r1,r2⟩ := copy_args s h.live
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_,?_⟩
  · exact r0.trans h.stage
  · exact r1.trans h.config
  · exact r2

theorem At.decompress_call (h : At f s 83) (last : s.regs.get .rax = f.stage + 32) :
    let t := execute decompressArgs s
    At f t (site .decompress) ∧ t.mem = s.mem ∧
    t.regs.get .rdi = f.stage + 32 ∧
    t.regs.get .rsi = f.sp := by
  obtain ⟨ready,r0,r1⟩ := decompress_args s h.live
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_⟩
  · exact r0.trans last
  · exact r1.trans h.stack

theorem At.hash_call (h : At f s 94) :
    let t := execute hashArgs s
    At f t (site .hash) ∧ t.mem = s.mem ∧
    t.regs.get .rdi = f.sp ∧
    t.regs.get .rsi = 64 ∧
    t.regs.get .rdx = f.stage + 72 ∧
    t.regs.get .rcx = 1 := by
  obtain ⟨ready,r0,r1,r2,r3⟩ := hash_args s h.live
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_,?_,?_⟩
  · exact r0.trans h.stack
  · exact r1
  · rw [r2,h.stage]
  · exact r3

theorem At.identity_call (h : At f s 240) :
    let t := execute identityArgs s
    At f t (site .identity) ∧ t.mem = s.mem ∧
    t.regs.get .rdi = f.stage ∧
    t.regs.get .rsi = f.pool ∧
    t.regs.get .rdx = 2 ∧
    t.regs.get .rcx = f.pool + 2 ∧
    t.regs.get .r8 = 2 := by
  obtain ⟨ready,r0,r1,r2,r3,r4⟩ := identity_args s h.live
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_,?_,?_,?_⟩
  · exact r0.trans h.stage
  · rw [r1,h.pc,Frame.pool,poolDistance]
    bv_omega
  · exact r2
  · rw [r3,h.pc,Frame.pool,poolDistance]
    bv_omega
  · exact r4

theorem At.public_call (h : At f s 267) :
    let t := execute publicArgs s
    At f t (site .publicEntry) ∧ t.mem = s.mem ∧
    t.regs.get .rdi = f.stage ∧
    t.regs.get .rsi = f.pool + 24 ∧
    t.regs.get .rdx = 9 ∧
    t.regs.get .rcx = f.stage + 32 ∧
    t.regs.get .r8 = 33 := by
  obtain ⟨ready,r0,r1,r2,r3,r4⟩ := public_args s h.live
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_,?_,?_,?_⟩
  · exact r0.trans h.stage
  · rw [r1,h.pc,Frame.pool,poolDistance]
    bv_omega
  · exact r2
  · rw [r3,h.stage]
  · exact r4

theorem At.endpoint_call (h : At f s 297) :
    let t := execute endpointArgs s
    At f t (site .endpoint) ∧ t.mem = s.mem ∧
    t.regs.get .rdi = f.stage ∧
    t.regs.get .rsi = f.config + 80 := by
  obtain ⟨ready,r0,r1⟩ := endpoint_args s h.live
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_⟩
  · exact r0.trans h.stage
  · rw [r1,h.config]

theorem At.build_call (h : At f s 309) :
    let t := execute buildArgs s
    At f t (site .build) ∧ t.mem = s.mem ∧
    t.regs.get .rdi = f.stage := by
  obtain ⟨ready,r0⟩ := build_args s h.live
  refine ⟨h.advance ready (by decide),ready.memory,?_⟩
  · exact r0.trans h.stage

theorem At.publish_call (h : At f s 322) :
    let t := execute publishArgs s
    At f t (site .publish) ∧ t.mem = s.mem ∧
    t.regs.get .rdi = f.output ∧
    t.regs.get .rsi = f.stage ∧
    t.regs.get .rdx = 2096 := by
  obtain ⟨ready,r0,r1,r2⟩ := publish_args s h.live
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_,?_⟩
  · exact r0.trans h.output
  · exact r1.trans h.stage
  · exact r2

theorem At.clear_call (h : At f s 338) (last : s.regs.get .rax = f.output + 2096) :
    let t := execute clearArgs s
    At f t (site .clear) ∧ t.mem = s.mem ∧
    t.regs.get .rdi = f.output + 2096 ∧
    t.regs.get .rsi = 243296 := by
  obtain ⟨ready,r0,r1⟩ := clear_args s h.live
  refine ⟨h.advance ready (by decide),ready.memory,?_,?_⟩
  · exact r0.trans last
  · exact r1

end Discv5.Init.X86_64
