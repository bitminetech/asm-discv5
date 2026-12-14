import Requirements.Discv5PacketDecodeRISCV64

namespace Discv5.PacketDecode.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Requirements Equal)
open Discv5.Reseed.RISCV64 (NativeEffects PeerWrite)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open EthLibPacket.Networking.Discv5 (mask Packet Authdata)

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

theorem baseline : Equal requirements where
  reference := by
    refine ⟨reference_matches_packet, ?_⟩
    intro layout ordinary p linked s packet node m plan ops final ctx call
    obtain ⟨_, _, full⟩ := call.recovers ctx
    exact full.output ctx
  abi := by
    intro layout ordinary p linked s packet node m plan ops final ctx call
    obtain ⟨_, _, full⟩ := call.recovers ctx
    exact full.abi ctx
  memorySafety := by
    constructor
    · intro layout ordinary p linked s packet node m plan ops final ctx call
      obtain ⟨_, _, full⟩ := call.recovers ctx
      refine ⟨full.frame, full.cursor.physical, full.shared ctx, ⟨_, full.observed⟩, ?_⟩
      rintro trace ⟨⟨t, ran⟩, _⟩
      exact ran.safe ctx
    · intro layout ordinary p linked s packet node m ops final ctx call
      obtain ⟨_, _, full⟩ := call.recovers ctx
      exact full.serial
  termination := by
    intro layout ordinary p linked s packet node m plan ctx
    obtain ⟨ops, final, _, _, full⟩ := full_run ctx plan
    exact ⟨⟨_, _, full.completed, full.bounded ctx, fun _ _ => full.completed.unique⟩,
      fun _ _ path => (full.completed.longest path).trans (full.bounded ctx)⟩
  concurrency := by
    intro layout ordinary p linked s packet node m plan ctx
    obtain ⟨_, _, _, _, full⟩ := full_run ctx plan
    exact ⟨separated ctx, _, _, full.completed, full.output ctx, full.abi ctx,
      full.frame, _, full.observed⟩
  publicTrace := by
    intro layout ordinary p linked s t packet node m n left right ops more final last a b same l r
    exact common_trace a b same l r
  disclosure := by
    intro layout ordinary p linked s t packet node m n left right ops more final last a b same l r
    obtain ⟨_, _, first⟩ := l.recovers a
    obtain ⟨_, _, second⟩ := r.recovers b
    have x := first.output a
    have y := second.output b
    exact ⟨x.status.trans y.status.symm, x, y⟩
  timing := by
    intro charge layout ordinary p linked s t packet node m n left right ops more final last a b same l r
    obtain ⟨obs, first, second, len⟩ := common_trace a b same l r
    exact ⟨obs, first, second, congrArg (charge obs) len⟩
  effects := by
    intro layout ordinary p linked s packet node m plan ops final ctx call
    obtain ⟨_, _, full⟩ := call.recovers ctx
    exact ⟨full.segment.effects, full.segment.steps⟩

end Discv5.PacketDecode.RISCV64

theorem RISCV64.discv5_packet_decode.equal :
    Discv5.Baseline.Equal Discv5.PacketDecode.RISCV64.requirements :=
  Discv5.PacketDecode.RISCV64.baseline
