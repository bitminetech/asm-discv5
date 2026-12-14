import Requirements.Discv5ChallengeNewRISCV64

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.Baseline (Requirements Equal)
open Discv5.Reseed.RISCV64 (NativeABI NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

theorem baseline : Equal requirements where
  reference := by
    refine ⟨packet_agrees, ?_⟩
    intro layout ordinary p copy store linked s m plan n code ctx run
    obtain ⟨_, full⟩ := run.recovers ctx
    exact ⟨(native_output ctx.entry full.state.native full.result).1, clearBytes_length _ _ _ _⟩
  abi := by
    intro layout ordinary p copy store linked s m plan n code ctx run
    obtain ⟨_, full⟩ := run.recovers ctx
    exact full.abi ctx.entry
  memorySafety := by
    constructor
    · intro layout ordinary p copy store linked s m plan n code ctx run
      obtain ⟨t, full⟩ := run.recovers ctx
      exact ⟨full.frame, full.state.physical, ⟨t, full.record⟩, fun _ r => r.safe ctx.entry⟩
    · intro layout ordinary p copy store linked s m n code ctx run
      obtain ⟨_, full⟩ := run.recovers ctx
      exact full.serial
  termination := by
    intro layout ordinary p copy store linked s m plan ctx
    obtain ⟨n, code, _, full⟩ := full_run ctx plan
    exact ⟨⟨n, code, full.complete, full.bound, fun _ _ other => full_unique full other.actual other.returned⟩,
      fun _ _ path => CompletedCall.bounded ctx path⟩
  concurrency := by
    intro layout ordinary p copy store linked s m plan ctx
    obtain ⟨n, code, _, full⟩ := full_run ctx plan
    exact ⟨n, code, full.complete, (native_output ctx.entry full.state.native full.result).1,
      (full.abi ctx.entry).1, full.frame, full.complete.observed ctx⟩
  publicTrace := by
    intro layout ordinary p copy store linked s t m n left right a b x y u v one two same l r
    exact observed_public one two same l r
  disclosure := by
    constructor
    · intro layout ordinary p copy store linked s m plan n code ctx run
      obtain ⟨_, full⟩ := run.recovers ctx
      exact (native_output ctx.entry full.state.native full.result).2
    · intro layout ordinary p copy store linked s t m n left right a b x y one two same l r
      obtain ⟨_, first⟩ := l.recovers one
      obtain ⟨_, second⟩ := r.recovers two
      exact outputs_agree same (native_output one.entry first.state.native first.result).1
        (native_output two.entry second.state.native second.result).1
  timing := by
    intro cost layout ordinary p copy store linked s t m n left right a b x y u v one two same l r
    obtain ⟨obs, len⟩ := observed_public one two same l r
    rw [obs, len]
  effects := by
    intro layout ordinary p copy store linked s m plan n code ctx run
    obtain ⟨_, full⟩ := run.recovers ctx
    exact ⟨full.effects, full.execution⟩

end Discv5.ChallengeNew.RISCV64

theorem RISCV64.discv5_challenge_new.equal :
    Discv5.Baseline.Equal Discv5.ChallengeNew.RISCV64.requirements :=
  Discv5.ChallengeNew.RISCV64.baseline
