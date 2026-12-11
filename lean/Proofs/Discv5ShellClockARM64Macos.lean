import Requirements.Discv5ShellClockARM64Macos
import Proofs.Discv5ShellClockARM64MacosEffects

namespace Discv5.ShellClock.ARM64.Macos
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

theorem prove (callee : Equal Discv5.ShellNow.ARM64.MacOS.requirements) : Equal requirements := by
  constructor
  · intro clockAPI rngAPI c r s t trace entry run
    exact (reference_all callee entry c r run).1
  · intro clockAPI rngAPI c r s t trace entry run
    have restored := universal_restored callee entry c r run
    exact ⟨restored.1, restored.2.1, restored.2.2,
      universal_extra callee entry c r run, universal_vector callee entry c r run⟩
  · intro clockAPI rngAPI c r s t trace entry run
    have granted := caller_access_granted callee entry c r run
    have childGranted := child_access_granted callee entry c r run
    have witness : ∃ a, Replay s.pc (continuation s) rngAPI (destination s) r s trace.before a ∧
        a.pc = childBase s.pc ∧ a.readReg64 .lr = sitePC s.pc 8 ∧
        ∀ e ∈ trace.clock, Discv5.ShellNow.ARM64.System.Granted .macos clockAPI a e := by
      cases run with
      | returned before pc called after endPC =>
        obtain ⟨rfl, _⟩ := before.unique_child entry (prepare entry r) pc (child_pc s)
        exact ⟨childEntry s, before, pc, child_link s, childGranted⟩
    have lease := entropy_lease s entry r
    exact ⟨granted, witness, universal_frame callee entry c r run, lease.1, lease.2⟩
  · intro clockAPI rngAPI c r s entry
    have existsRun : ∃ t trace, Completed s clockAPI rngAPI c r t trace ∧ trace.length ≤ 64 := by
      by_cases zero : Discv5.ShellNow.ARM64.System.result .macos c.value = 0#64
      · obtain ⟨child, events, trace, done, abi, result, canonical, status, pc, sp, restored, before, childTrace, after, bound⟩ := clock_zero_run callee entry c r zero
        exact ⟨_, trace, canonical, by omega⟩
      · obtain ⟨child, events, trace, done, abi, result, canonical, status, pc, sp, restored, bound, afterBound, before, childTrace, after⟩ := positive_run callee entry c r zero
        exact ⟨_, trace, canonical, by omega⟩
    obtain ⟨terminal, trace, canonical, bound⟩ := existsRun
    refine ⟨_, trace, canonical, bound, fun _ _ other => canonical.unique entry other, ?_, ?_⟩
    · intro mid front segment
      obtain ⟨frontBound, rest, tail⟩ := before_extend entry r segment
      exact ⟨frontBound, childEntry s, rest, tail, child_pc s, child_link s⟩
    · intro a pre segment atChild
      obtain ⟨rfl, _⟩ := segment.unique_child entry (prepare entry r) atChild (child_pc s)
      constructor
      · intro mid childEvents segment
        have p := child_progress callee entry c segment
        exact ⟨by omega, p.2⟩
      · intro returned childEvents called mid front segment
        have p := after_extend callee entry c r called segment
        exact ⟨by omega, p.2⟩
  · intro clockAPI rngAPI c r s t trace entry run a b peer
    obtain ⟨after, replay, sameStatus, cells⟩ := peer_outcome callee entry c r run peer b
    have e := patch_entry entry peer b
    have oldRestored := (universal_restored callee entry c r run).2.2
    have newRestored := (universal_restored callee e c r replay).2.2
    have oldExtra := universal_extra callee entry c r run
    have newExtra := universal_extra callee e c r replay
    have oldVector := universal_vector callee entry c r run
    have newVector := universal_vector callee e c r replay
    have result := reference_all callee e c r replay
    refine ⟨after, replay, sameStatus, ?_, ?_, ?_, ?_, cells⟩
    · rcases oldRestored with ⟨a19,a20,a21,a22,a23,a24,a29⟩
      rcases newRestored with ⟨b19,b20,b21,b22,b23,b24,b29⟩
      exact ⟨b19.trans a19.symm, b20.trans a20.symm, b21.trans a21.symm,
        b22.trans a22.symm, b23.trans a23.symm, b24.trans a24.symm, b29.trans a29.symm⟩
    · intro reg hr
      exact (newExtra reg hr).trans (oldExtra reg hr).symm
    · intro reg lo hi
      exact (newVector reg lo hi).trans (oldVector reg lo hi).symm
    · exact result.1
  · intro clockAPI otherClock rngAPI otherRng c d r q s u t v trace other leftEntry rightEntry same left right
    exact public_trace callee leftEntry rightEntry same left right
  · intro clockAPI otherClock rngAPI otherRng c d r q s u t v trace other leftEntry rightEntry same left right
    exact public_status callee leftEntry rightEntry same left right
  · intro cost childCost divide clockAPI otherClock rngAPI otherRng c d r q s u t v trace other leftEntry rightEntry same left right
    rw [public_trace callee leftEntry rightEntry same left right]
    exact ⟨rfl, fun samples => by rw [samples]⟩
  · intro clockAPI rngAPI c r s t trace entry run
    exact ⟨universal_ambient callee entry c r run, exact_random_events callee entry c r run⟩
end Discv5.ShellClock.ARM64.Macos
