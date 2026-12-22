import Proofs.Discv5ShellClockRISCV64LinuxCompose
import Proofs.Discv5ShellClockRISCV64LinuxDeterminism

namespace Discv5.ShellClock.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (ClockCompletion)

theorem peer_stable {p : Placement} {s : Machine} {a : Address} (peer : Peer p s a) (b : BitVec 8) :
    Stable p (pc s) s (patch s a b) := by
  refine ⟨⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, MetadataFrame.insert peer.1 _⟩, ?_⟩
  intro v pinned
  have different : a.toNat ≠ (p.backing v).toNat :=
    fun eq => peer.2.1 v pinned (BitVec.eq_of_toNat_eq eq.symm)
  simp [patch, Std.ExtHashMap.getElem?_insert, different]

theorem Entry.patched {p : Placement} {s : Machine} (entry : Entry p s) {a : Address}
    (peer : Peer p s a) (b : BitVec 8) : Entry p (patch s a b) := by
  refine { entry with boundary := ?_ }
  have compatible {t : Machine} (live : CPUStable p (patch s a b) t) :
      CPUStable p s t := ⟨(peer_stable peer b).1.1.trans live.1,
        (peer_stable peer b).1.2.trans live.2⟩
  refine { entry.boundary with
    profile := ?_
    fetch := ?_
    read := ?_
    store := ?_
    unmasked := ?_
    dataProfile := ?_ }
  · exact fun t live => entry.boundary.profile t (compatible live)
  · intro t live address w width span unchanged
    apply entry.boundary.fetch t (compatible live) address w width span
    intro index fit
    rw [unchanged index fit]
    apply (peer_stable peer b).2
    exact span.elim (fun h => Or.inl (h _ fit)) (fun h => Or.inr (h _ fit))
  · exact fun t live => entry.boundary.read t (compatible live)
  · exact fun t live => entry.boundary.store t (compatible live)
  · exact fun t live => entry.boundary.unmasked t (compatible live)
  · exact fun t live => entry.boundary.dataProfile t (compatible live)

/-- Disjoint peer writes remain visible while the result and public
trace are preserved. The footprint held exclusively by the two nested
frames and the Tick stays outside the peer's permission. -/
theorem peer_outcome (callee : Equal Discv5.ShellNow.LinuxRISCV64.requirements)
    {p : Placement} {s t : Machine} {clock : ClockCompletion} {random : RandomReply}
    {trace : List Observation} (e : Entry p s) (completed : Finished p clock random s t trace)
    {a : Address} (peer : Peer p s a) (b : BitVec 8) :
    ∃ after, Finished p clock random (patch s a b) after trace ∧
      after.regs.get? .x10 = t.regs.get? .x10 ∧
      Kept t after ∧ Restored t after ∧
      (∀ value, reference clock.reply random = .ok value → outputRead p after (destination s) value) ∧
      FramePreserved p s (patch t a b) after := by
  obtain ⟨t₀, trace₀, before, _, firstTrace, firstKept, firstRestored, firstMemory, _, _, firstStatus⟩ :=
    run_composed callee e clock random
  obtain ⟨eqState, eqTrace⟩ := finished_unique completed before
  subst t₀
  have canonicalTrace : trace = programTrace s clock random := eqTrace.trans firstTrace
  obtain ⟨after, events, run, _, afterTrace, finalKept, finalRestored, finalMemory, _, output, status⟩ :=
    run_composed callee (e.patched peer b) clock random
  have traceEq : events = trace := afterTrace.trans canonicalTrace.symm
  refine ⟨after, traceEq ▸ run, status.trans firstStatus.symm, ?_, ?_, output, ?_⟩
  · exact ⟨fun r keep => (finalKept.registers r keep).trans (firstKept.registers r keep).symm,
      finalKept.tags.trans firstKept.tags.symm, finalKept.output.trans firstKept.output.symm,
      finalKept.counter.trans firstKept.counter.symm, finalKept.choice.trans firstKept.choice.symm⟩
  · rcases firstRestored with ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩
    rcases finalRestored with ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩
    exact ⟨l0.trans f0.symm, l1.trans f1.symm, l2.trans f2.symm, l3.trans f3.symm,
      l4.trans f4.symm, l5.trans f5.symm, l6.trans f6.symm, l7.trans f7.symm⟩
  · intro physical outside
    rw [finalMemory physical outside]
    simp only [patch, Std.ExtHashMap.getElem?_insert, firstMemory physical outside]

end Discv5.ShellClock.RISCV64.Linux
