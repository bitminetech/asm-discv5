import Proofs.Discv5ShellClockARM64MacosGrants

namespace Discv5.ShellClock.ARM64.Macos
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

theorem entropy_lease (s : State) {clockAPI rngAPI : Address} (entry : Entry clockAPI rngAPI s) (reply : RandomCompletion) :
    s.mem.canWrite (destination s + 8#64) 32 = true ∧
      ∀ a ∈ (expectedRandom s reply).touched, (entropy s).Contains a := by
  constructor
  · have all := entry.tickWrite
    unfold Memory.canWrite at all ⊢
    rw [show 40 = 8 + 32 by decide, Discv5.Zero.ARM64.allPerm_split] at all
    exact (Bool.and_eq_true_iff.mp all).2
  · intro a listed
    obtain ⟨⟨byte, i⟩, member, eq⟩ := List.mem_map.mp listed
    have atIndex := List.mk_mem_zipIdx_iff_getElem?.mp member
    have size := (List.getElem?_eq_some_iff.mp atIndex).1
    have bounded := reply.bounded
    rw [← eq]
    change (entropy s).Contains (destination s + 8#64 + BitVec.ofNat 64 i)
    apply Discv5.Bucket.ARM64.offset_in
    · have valid := entry.tickValid
      change (destination s).toNat + 40 ≤ 2^64 at valid
      change (destination s + 8#64).toNat + 32 ≤ 2^64
      rw [BitVec.toNat_add_of_lt (by simp only [BitVec.toNat_ofNat]; omega)]
      simp only [BitVec.toNat_ofNat]
      omega
    · change i < 32
      omega


theorem return_ambient (s : State) : ambient (returnState s) = ambient s := by rfl

theorem exit_ambient (s child : State) (rngAPI : Address) (random : RandomCompletion) :
    ambient (exitStart s child rngAPI random) = ambient child := by
  by_cases zero : random.status = 0#32 <;> simp only [exitStart, zero, ite_true, ite_false] <;> rfl

theorem child_ambient (callee : Equal Discv5.ShellNow.ARM64.MacOS.requirements)
    {clockAPI rngAPI : Address} {s child : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) {events : List Discv5.ShellNow.ARM64.System.Observation}
    (done : Discv5.ShellNow.ARM64.System.Returned .macos (childBase s.pc) clockAPI (sitePC s.pc 8) clock
      (childEntry s) events child) : ambient child = ambient s := by
  have actual := done
  rw [← child_pc s, ← child_link s] at actual
  have effect := (callee.effects clockAPI clock (childEntry s) child events (checked_child_entry entry) actual).1
  have eq := congrArg ambient effect
  exact eq

theorem universal_ambient (callee : Equal Discv5.ShellNow.ARM64.MacOS.requirements)
    {clockAPI rngAPI : Address} {s t : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) (random : RandomCompletion)
    {trace : Transcript} (run : Completed s clockAPI rngAPI clock random t trace) : ambient t = ambient s := by
  by_cases zero : Discv5.ShellNow.ARM64.System.result .macos clock.value = 0#64
  · obtain ⟨child, events, tr, done, abi, result, canonical, status, pc, sp, restored, before, childTrace, after, bound⟩ := clock_zero_run callee entry clock random zero
    obtain ⟨rfl, rfl⟩ := run.unique entry canonical
    rw [return_ambient]
    change ambient child = ambient s
    exact child_ambient callee entry clock done
  · obtain ⟨child, events, tr, done, abi, result, canonical, status, pc, sp, restored, bound, afterBound, before, childTrace, after⟩ := positive_run callee entry clock random zero
    obtain ⟨rfl, rfl⟩ := run.unique entry canonical
    rw [return_ambient, exit_ambient]
    exact child_ambient callee entry clock done

theorem exact_random_events (callee : Equal Discv5.ShellNow.ARM64.MacOS.requirements)
    {clockAPI rngAPI : Address} {s t : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) (reply : RandomCompletion)
    {trace : Transcript} (run : Completed s clockAPI rngAPI clock reply t trace) :
    (trace.before ++ trace.after).filterMap Observation.random =
      (if Discv5.ShellNow.ARM64.System.result .macos clock.value = 0 then [] else [expectedRandom s reply]) := by
  rw [trace_all callee entry clock reply run]
  by_cases clockZero : Discv5.ShellNow.ARM64.System.result .macos clock.value = 0#64 <;>
    by_cases zero : reply.status = 0#32 <;>
    simp [canonicalTrace, zeroTrace, canonicalImport, clockZero, zero, prefixTrace, setupTrace, saveTrace,
      statusTrace, returnTrace]
end Discv5.ShellClock.ARM64.Macos
