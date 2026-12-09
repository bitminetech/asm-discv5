import Proofs.Discv5ShellClockARM64WindowsPeer

namespace Discv5.ShellClock.ARM64.Windows
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

theorem universal_restored (callee : Equal Discv5.ShellNow.ARM64.Windows.requirements)
    {clockAPI rngAPI : Address} {s t : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) (random : RandomCompletion)
    {trace : Transcript} (run : Completed s clockAPI rngAPI clock random t trace) :
    t.pc = continuation s ∧ t.sp = s.sp ∧ Restored s t := by
  obtain ⟨child, events, tr, done, abi, result, canonical, status, pc, sp, restored, bound, afterBound, before, childTrace, after⟩ :=
    complete_run callee entry clock random
  obtain ⟨rfl, rfl⟩ := run.unique entry canonical
  exact ⟨pc, sp, restored⟩

theorem extra_child {s child : State} (abi : Discv5.ShellNow.ARM64.System.ABI (childEntry s) child) :
    ExtraSaved s child := by
  intro r hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    first | exact (abi.2.2.2.1 _ (by decide)).trans (by rfl)

theorem extra_return (current : State) : ExtraSaved current (returnState current) := by
  intro r hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    exact return_other_register current _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)

theorem extra_exit (s child : State) (rngAPI : Address) (random : RandomCompletion) :
    ExtraSaved child (exitStart s child rngAPI random) := by
  intro r hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    by_cases zero : random.status = 0#32 <;> simp only [exitStart, zero, ite_true, ite_false] <;> rfl

theorem universal_extra (callee : Equal Discv5.ShellNow.ARM64.Windows.requirements)
    {clockAPI rngAPI : Address} {s t : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) (random : RandomCompletion)
    {trace : Transcript} (run : Completed s clockAPI rngAPI clock random t trace) : ExtraSaved s t := by
  obtain ⟨child, events, tr, done, abi, result, canonical, status, pc, sp, restored, bound, afterBound, before, childTrace, after⟩ :=
    complete_run callee entry clock random
  obtain ⟨rfl, rfl⟩ := run.unique entry canonical
  intro r hr
  exact (extra_return _ r hr).trans ((extra_exit s child rngAPI random r hr).trans (extra_child abi r hr))

theorem vector_exit {s child : State} (rngAPI : Address) (random : RandomCompletion) : VectorSaved child (exitStart s child rngAPI random) := by
  intro r lo hi
  by_cases zero : random.status = 0#32 <;>
    simp only [exitStart, zero, ite_true, ite_false, postBranch, afterRandom, RandomCompletion.state,
      importedCall, addressLoaded, pageLoaded, callRandom, rngCall, readyRandom, randomReady, randomLength,
      randomAddress, randomHandle, storedTime, timestampStored, positiveBranch, clockIdentity, setSuccess,
      Discv5.Model.NodeCount.ARM64.writeAt, State.setPC, State.advancePC, State.writeReg64, State.setMem,
      VRegFile.read, lo, hi, true_and, ite_true] <;> simp <;> bv_decide

theorem universal_vector (callee : Equal Discv5.ShellNow.ARM64.Windows.requirements)
    {clockAPI rngAPI : Address} {s t : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) (random : RandomCompletion)
    {trace : Transcript} (run : Completed s clockAPI rngAPI clock random t trace) : VectorSaved s t := by
  obtain ⟨child, events, tr, done, abi, result, canonical, status, pc, sp, restored, bound, afterBound, before, childTrace, after⟩ :=
    complete_run callee entry clock random
  obtain ⟨rfl, rfl⟩ := run.unique entry canonical
  intro r lo hi
  rw [return_vregs]
  exact (vector_exit rngAPI random r lo hi).trans (abi.2.2.2.2 r lo hi)
end Discv5.ShellClock.ARM64.Windows
