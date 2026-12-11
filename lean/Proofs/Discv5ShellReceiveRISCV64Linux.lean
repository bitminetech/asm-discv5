import Requirements.Discv5ShellReceiveRISCV64Linux

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)

private theorem certified {place table socket deadline s original t trace effects}
    (entry : Entry place table socket deadline s) (known : agrees s original)
    {native : Exchange socket deadline} (accepted : native.Accepts effects)
    (done : Finished place s t trace effects) :
    ∃ state, VerifiedRun place s original native state ∧
      t = state.machine ∧ trace = state.trace ∧ effects = state.effects := by
  obtain ⟨state, run⟩ := verifiedRun entry original known native
  have canonical : Finished place s state.machine state.trace state.effects := ⟨run.ret.replay, run.ret.address⟩
  exact ⟨state, run, canonical.unique done (accepted.trans run.inputs.symm)⟩

private theorem returnOutsideClock {place table socket deadline s} (entry : Entry place table socket deadline s) :
    link s ≠ clockBase (pc s) := by
  intro same
  apply entry.returnOutside
  rw [same]
  refine ⟨clockCode s, by simp [executableRegions], ?_⟩
  have valid := entry.valid (clockCode s) (by simp [stableRegions, executableRegions])
  have first := offset_in_region valid (i := 0) (show 0 < 52 by decide)
  change (clockCode s).Contains (clockBase (pc s) + 0#64) at first
  simpa only [BitVec.add_zero] using first

private theorem returnOutsideEndpoint {place table socket deadline s} (entry : Entry place table socket deadline s) :
    link s ≠ endpointBase (pc s) := by
  intro same
  apply entry.returnOutside
  rw [same]
  refine ⟨endpointCode s, by simp [executableRegions], ?_⟩
  have valid := entry.valid (endpointCode s) (by simp [stableRegions, executableRegions])
  have first := offset_in_region valid (i := 0) (show 0 < 140 by decide)
  change (endpointCode s).Contains (endpointBase (pc s) + 0#64) at first
  simpa only [BitVec.add_zero] using first

private theorem pairedPublic {place table socket deadline s original u t v trace other effects alternate}
    (entry : Entry place table socket deadline s) (known : agrees s original)
    {native : Exchange socket deadline} (accepted : native.Accepts effects)
    (pair : Paired place s u t v trace other effects alternate) :
    trace = other ∧ PublicView (EventBacking place s) t v := by
  obtain ⟨initial, inputs, left, right⟩ := pair
  obtain ⟨state, checked, rfl, rfl, rfl⟩ := certified entry known accepted left
  obtain ⟨final, actual, replay, receipt, coupled⟩ := checked.ret.peers.expose u.mem initial.2
    u.mem (alternate.map Effect.input) initial.2 inputs
  rw [initial.replace] at replay
  have stopped : final.regs.get? .PC = some (link u) := by
    have regs := congrArg (fun m : Machine => m.regs) coupled.1
    change state.machine.regs = final.regs at regs
    rw [← regs, ← initial.replace]
    exact left.2
  obtain ⟨rfl, equal, _⟩ := (show Finished place u final state.trace actual from ⟨replay, stopped⟩).unique
    right receipt.symm
  exact ⟨equal.symm, coupled⟩

private theorem Exchange.inputBound {socket deadline} (native : Exchange socket deadline) :
    native.inputs.length ≤ 5 := by
  obtain ⟨first, live, primary, finite, outcome, waits, delivery⟩ := native
  unfold Exchange.inputs
  rw [List.length_append, List.length_append]
  have tail : waits.nativeTail.length ≤ 2 := by cases waits <;> simp [WaitPlan.nativeTail]
  have last : delivery.inputs.length ≤ 1 := by cases delivery <;> simp [Delivery.inputs]
  change 2 + waits.nativeTail.length + delivery.inputs.length ≤ 5
  omega

theorem equal : Equal requirements where
  reference := by
    intro place table socket deadline s original t trace effects native entry known accepted done
    obtain ⟨state, run, rfl, _, _⟩ := certified entry known accepted done
    have zero := run.ret.regs .a0
    rw [run.value] at zero
    exact ⟨zero, run.image, native.zeroIdleReached⟩
  abi := by
    intro place table socket deadline s original t trace effects native entry known accepted done
    obtain ⟨state, run, rfl, _, _⟩ := certified entry known accepted done
    have frame := run.ret.frame
    refine ⟨run.ret.address, ?_, ?_, ?_, frame.registers, frame.tags, frame.output, frame.counter, frame.choice⟩
    · rw [← run.value]; exact run.ret.regs .a0
    · rw [← run.stack]; exact run.ret.regs .stack
    · intro i
      rw [← run.restored i]
      exact run.ret.regs (savedRegister i)
  memorySafety := by
    intro place table socket deadline s original t trace effects native entry known accepted done
    obtain ⟨state, run, rfl, rfl, _⟩ := certified entry known accepted done
    exact ⟨run.ret.replay.traceSafe entry, run.ret.frame.memory⟩
  termination := by
    refine ⟨?_, pendingBehavior⟩
    intro place table socket deadline s original native entry known
    obtain ⟨state, run⟩ := verifiedRun entry original known native
    have finished : Finished place s state.machine state.trace state.effects := ⟨run.ret.replay, run.ret.address⟩
    refine ⟨state.machine, state.trace, state.effects, finished, run.inputs, run.traceBound, ?_, ?_⟩
    · intro u other actual accepted done
      exact finished.unique done (accepted.trans run.inputs.symm)
    · intro mid pre used rest path split
      obtain ⟨suffix, eq, _⟩ := path.extendTrace finished split (returnOutsideClock entry) (returnOutsideEndpoint entry)
      have length := run.traceBound
      rw [eq, List.length_append] at length
      refine ⟨by omega, ?_⟩
      intro event observed
      apply run.ret.replay.traceSafe entry event
      rw [eq]
      exact List.mem_append_left suffix observed
  concurrency := by
    refine ⟨?_, ?_, ?_⟩
    · intro place table socket deadline s original t trace effects native entry known accepted done a byte peer
      obtain ⟨state, run, rfl, rfl, rfl⟩ := certified entry known accepted done
      exact ⟨run.ret.peers.transport a byte peer, done.2⟩
    · intro place table socket deadline s original native entry known
      obtain ⟨state, run⟩ := verifiedRun entry original known native
      have done : Finished place s state.machine state.trace state.effects := ⟨run.ret.replay, run.ret.address⟩
      refine ⟨state.machine, state.trace, state.effects, done, run.inputs, ?_⟩
      intro mid pre used rest path split a byte peer
      exact path.commute done run.ret.peers split (returnOutsideClock entry) (returnOutsideEndpoint entry) a byte peer
    · intro place table socket deadline s fd identity entry distinct
      exact { entry with owns := by simpa [Owns, Ne.symm distinct] using entry.owns }
  publicTrace := by
    intro place table socket deadline s original u t v trace other effects alternate native entry known accepted pair
    exact (pairedPublic entry known accepted pair).1
  disclosure := by
    intro place table socket deadline s original u t v trace other effects alternate native entry known accepted pair
    exact (pairedPublic entry known accepted pair).2
  timing := by
    intro cost place table socket deadline s original u t v trace other effects alternate native entry known accepted pair
    rw [(pairedPublic entry known accepted pair).1]
  effects := by
    intro place table socket deadline s original t trace effects native entry known accepted done
    obtain ⟨state, run, _, _, rfl⟩ := certified entry known accepted done
    have length := native.inputBound
    rw [← run.inputs, List.length_map] at length
    exact ⟨entry.owns, accepted, length, run.native⟩

end Discv5.ShellReceive.RISCV64.Linux
