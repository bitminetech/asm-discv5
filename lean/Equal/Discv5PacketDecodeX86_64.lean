import Requirements.Discv5PacketDecodeX86_64

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline

private theorem public_execution (a b : Invocation) (envA : a.Environment) (envB : b.Environment)
    (tickA tickB : Nat) (same : SamePublic a b) :
    ∃ outA outB events, a.Scheduled envA tickA events outA ∧ b.Scheduled envB tickB events outB ∧
      a.Result outA ∧ b.Result outB ∧ a.reference = b.reference := by
  rcases a with ⟨pA, a, cpuA, packetA, nodeA, entryA⟩
  rcases b with ⟨pB, b, cpuB, packetB, nodeB, entryB⟩
  rcases same with ⟨rfl, rfl, rfl, inputs⟩
  obtain ⟨outA, outB, events, runA, runB, resultA, resultB⟩ :=
    entryA.decode_public entryB inputs envA envB tickA tickB
  exact ⟨outA, outB, events, runA, runB, resultA, resultB, rfl⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro c env tick
    exact c.entry.decode_call env tick
  · intro c env tick
    obtain ⟨out, events, ran, result⟩ := c.entry.decode_call env tick
    exact ⟨out, events, ran, result.toReturned, ran.platform⟩
  · intro c env tick
    obtain ⟨out, events, ran, result⟩ := c.entry.decode_call env tick
    refine ⟨out, events, ran, result, ran.authorized c.entry.authorityScope, ?_⟩
    intro x held h
    exact ran.unwritten c.entry.authorityScope x h (fun i cpu => env.keeps i cpu x held)
  · intro c env tick
    obtain ⟨out, events, ran, result, steps⟩ := c.entry.decode_bounded env tick
    exact ⟨out, events, ran, steps, result.toReturned, ran.platform⟩
  · intro c env tick
    obtain ⟨out, events, ran, result⟩ := c.entry.decode_call env tick
    exact ⟨out, events, ran, result, ran.race_free c.entry.authorityScope⟩
  · intro a b envA envB tickA tickB same
    obtain ⟨outA, outB, events, runA, runB, resultA, resultB, _⟩ := public_execution a b envA envB tickA tickB same
    exact ⟨outA, outB, events, runA, runB, resultA.pc, resultB.pc⟩
  · intro a b envA envB tickA tickB same
    obtain ⟨outA, outB, events, runA, runB, resultA, resultB, ref⟩ := public_execution a b envA envB tickA tickB same
    exact ⟨outA, outB, events, runA, runB, resultA, resultB,
      resultA.status.trans ((congrArg (returnStatus ∘ Option.isSome) ref).trans resultB.status.symm), ref⟩
  · intro a b envA envB tickA tickB cost same
    obtain ⟨outA, outB, events, runA, runB, _, _, _⟩ := public_execution a b envA envB tickA tickB same
    exact ⟨outA, outB, events, events, runA, runB, rfl⟩
  · intro c env tick
    obtain ⟨out, events, ran, result⟩ := c.entry.decode_call env tick
    refine ⟨out, events, ran, result, fun e _ => e.no_release_or_protection_change c.program, ?_⟩
    intro final trace serial
    exact ⟨serial.platform, fun x head frame =>
      serial.unwritten c.entry.authorityScope x (fun h => h.elim head frame) (fun _ _ => rfl)⟩

end Discv5.PacketDecode.X86_64

namespace X86_64.discv5_packet_decode

theorem equal : Discv5.Baseline.Equal requirements := Discv5.PacketDecode.X86_64.equal

#print axioms equal

end X86_64.discv5_packet_decode
