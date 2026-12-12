import Requirements.Discv5PacketDecodeARM64

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (borrow_accesses_race_free)

private abbrev Invocation.run (c : Invocation) (env : c.Environment) (tick : Nat) :=
  c.entry.scheduled c.copyPlaced c.loadBEPlaced env tick

private theorem public_execution (a b : Invocation) (envA : a.Environment) (envB : b.Environment)
    (tickA tickB : Nat) (same : SamePublic a b) :
    ∃ outA outB events, a.Scheduled envA tickA events outA ∧ b.Scheduled envB tickB events outB ∧
      a.Result outA ∧ b.Result outB ∧ a.reference = b.reference := by
  rcases a with ⟨baseA, copyA, ctrA, beA, callsA, cpuA, packetA, idA, entryA, copyPlaced, bePlaced⟩
  rcases b with ⟨baseB, copyB, ctrB, beB, callsB, cpuB, packetB, idB, entryB, _, _⟩
  rcases same with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, inputs⟩
  obtain ⟨outA, outB, events, first, second, resultA, resultB⟩ :=
    entryA.scheduled_public entryB inputs copyPlaced bePlaced envA envB tickA tickB
  exact ⟨outA, outB, events, first, second, resultA, resultB, rfl⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro c env tick
    obtain ⟨out, events, ran, _, result, _, _, _⟩ := c.run env tick
    exact ⟨out, events, ran, result⟩
  · intro c env tick
    obtain ⟨out, events, ran, _, result, _, _, _⟩ := c.run env tick
    exact ⟨out, events, ran, result.returnPC, result.stack, result.live, result.calleeSaved,
      schedule_platform c.entry.relocations ran⟩
  · intro c env tick
    obtain ⟨out, events, ran, _, result, accesses, frame, _⟩ := c.run env tick
    exact ⟨out, events, ran, result, accesses, frame⟩
  · intro c env tick
    obtain ⟨out, events, ran, bounded, result, _, _, _⟩ := c.run env tick
    exact ⟨out, events, ran, bounded, result.returnPC, result.stack, result.live, result.calleeSaved,
      schedule_platform c.entry.relocations ran⟩
  · intro c env tick
    obtain ⟨out, events, ran, _, result, granted, _, _⟩ := c.run env tick
    exact ⟨out, events, ran, result, fun e hit step cpu =>
      borrow_accesses_race_free _ _ _ (granted e hit) (env.accesses step cpu trivial)⟩
  · intro a b envA envB tickA tickB same
    obtain ⟨outA, outB, events, first, second, resultA, resultB, _⟩ := public_execution a b envA envB tickA tickB same
    exact ⟨outA, outB, events, first, second, resultA.returnPC, resultB.returnPC⟩
  · intro a b envA envB tickA tickB same
    obtain ⟨outA, outB, events, first, second, ra, rb, reference⟩ := public_execution a b envA envB tickA tickB same
    exact ⟨outA, outB, events, first, second, ra, rb, ra.result.trans ((congrArg returnStatus reference).trans rb.result.symm),
      reference⟩
  · intro a b envA envB tickA tickB cost same
    obtain ⟨outA, outB, events, first, second, _, _, _⟩ := public_execution a b envA envB tickA tickB same
    exact ⟨outA, outB, events, events, first, second, rfl⟩
  · intro c env tick
    obtain ⟨out, events, ran, _, result, granted, _, _⟩ := c.run env tick
    refine ⟨out, events, ran, result, fun event hit => (granted event hit).2.2, ?_⟩
    intro final trace done
    have effect := c.entry.serial_effects done
    exact ⟨effect.2.1, effect.2.2.1, (c.entry.serial_correct c.copyPlaced c.loadBEPlaced done).1.frame⟩

end Discv5.PacketDecode.ARM64

namespace ARM64.discv5_packet_decode

theorem equal : Discv5.Baseline.Equal requirements := Discv5.PacketDecode.ARM64.equal

#print axioms equal

end ARM64.discv5_packet_decode
