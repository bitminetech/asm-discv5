import Requirements.Discv5MessageDecryptARM64

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked Crypto.Reference
open Crypto.Baseline (borrow_accesses_race_free)

private abbrev Invocation.run (c : Invocation) (env : c.Environment) (tick : Nat) :=
  c.entry.native_scheduled env tick

private theorem public_execution (a b : Invocation) (envA : a.Environment) (envB : b.Environment)
    (tickA tickB : Nat) (same : SamePublic a b) :
    ∃ events outA outB, a.Scheduled envA tickA events outA ∧
      b.Scheduled envB tickB events outB ∧ outA.pc = a.cpu.readReg64 .lr ∧ outB.pc = b.cpu.readReg64 .lr := by
  rcases a with ⟨baseA, copyA, gcmA, callsA, cpuA, packetA, headerA, keyA, capacityA, entryA⟩
  rcases b with ⟨baseB, copyB, gcmB, callsB, cpuB, packetB, headerB, keyB, capacityB, entryB⟩
  rcases same with ⟨rfl, rfl, rfl, rfl, rfl, inputs, success⟩
  exact Entry.native_timing_scheduled entryA entryB inputs success envA envB tickA tickB

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro c env tick
    obtain ⟨out, events, ran, _, result, _, _⟩ := c.run env tick
    exact ⟨out, events, ran, result⟩
  · intro c env tick
    obtain ⟨out, events, ran, _, result, _, _⟩ := c.run env tick
    exact ⟨out, events, ran, result.abi, result.platform⟩
  · intro c env tick
    obtain ⟨out, events, ran, _, result, accesses, frame⟩ := c.run env tick
    exact ⟨out, events, ran, result, accesses, frame⟩
  · intro c env tick
    obtain ⟨out, events, ran, bounded, result, _, _⟩ := c.run env tick
    exact ⟨out, events, ran, bounded, result.abi⟩
  · intro c env tick
    obtain ⟨out, events, ran, _, result, granted, _⟩ := c.run env tick
    exact ⟨out, events, ran, result, fun e hit step cpu =>
      borrow_accesses_race_free _ _ _ (granted e hit) (env.accesses step cpu trivial)⟩
  · intro a b envA envB tickA tickB same
    obtain ⟨events, outA, outB, first, second, pcA, pcB⟩ := public_execution a b envA envB tickA tickB same
    exact ⟨outA, outB, events, first, second, pcA, pcB⟩
  · intro c env tick
    obtain ⟨out, events, ran, _, result, _, _⟩ := c.run env tick
    refine ⟨out, events, ran, result, fun p inside failure => result.outputFrame p inside ?_⟩
    change (openMessage c.packet.bytes c.header c.key c.capacity).1 ≠ 0 at failure
    simp [outputWrites, failure, Crypto.Baseline.Region.Contains]
  · intro a b envA envB tickA tickB cost same
    obtain ⟨events, outA, outB, first, second, _, _⟩ := public_execution a b envA envB tickA tickB same
    exact ⟨outA, outB, events, events, first, second, rfl⟩
  · intro c env tick
    obtain ⟨out, events, ran, _, result, granted, _⟩ := c.run env tick
    exact ⟨out, events, ran, result, fun event hit => (granted event hit).2.2⟩

end Discv5.MessageDecrypt.ARM64

namespace ARM64.discv5_message_decrypt

theorem equal : Discv5.Baseline.Equal requirements := Discv5.MessageDecrypt.ARM64.equal

#print axioms equal

end ARM64.discv5_message_decrypt
