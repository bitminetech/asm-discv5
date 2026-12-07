import Proofs.Discv5BucketARM64Compose

namespace Discv5.Bucket.ARM64

open Arm64 Discv5.Baseline

theorem finished_nonvolatile {s c : State} {log : List Discv5.LogDistance.ARM64.Access}
    (proof : Discv5.LogDistance.ARM64.EqualStatement) (entry : Entry s)
    (run : Discv5.LogDistance.ARM64.Completed (entered s) c log) :
    Nonvolatile s (finished s c) := by
  obtain ⟨_, _, _, frame⟩ := proof.abi _ _ _ (log_entry entry) run
  intro i h0 h2 h3 h4 h5
  by_cases fp : i = 29#5
  · subst i
    rfl
  by_cases lr : i = 30#5
  · subst i
    rfl
  have unchangedEntry : (entered s).regs.read i = s.regs.read i := by
    simp only [entered, prepared, pushed, State.setPC, State.advancePC, State.setMem, State.writeReg64,
      RegFile.write, RegFile.read]
    simp [fp, lr, h0]
  have unchangedEnd : (finished s c).regs.read i = c.regs.read i := by
    simp only [finished, restored, selected, lowered, State.setPC, State.advancePC, State.setPState,
      State.writeReg64, RegFile.write, RegFile.read]
    simp [fp, lr, h0]
  exact congrArg (fun val => if i == 31#5 then 0#64 else val)
    (unchangedEnd.trans ((frame.registers i h0 h2 h3 h4 h5).trans unchangedEntry))

theorem finished_ambient {s c : State} {log : List Discv5.LogDistance.ARM64.Access}
    (proof : Discv5.LogDistance.ARM64.EqualStatement) (entry : Entry s)
    (run : Discv5.LogDistance.ARM64.Completed (entered s) c log) :
    ambient (finished s c) = ambient s := by
  have ⟨_, _, _, frame⟩ := proof.abi _ _ _ (log_entry entry) run
  have same := congrArg ambient frame.ambient
  exact same

theorem finished_memory {s c : State} {log : List Discv5.LogDistance.ARM64.Access}
    (proof : Discv5.LogDistance.ARM64.EqualStatement) (entry : Entry s)
    (run : Discv5.LogDistance.ARM64.Completed (entered s) c log) :
    (finished s c).mem = s.mem.writeBytes (stack s).base (savedBytes s 6) :=
  (after_call proof entry run).memory

end Discv5.Bucket.ARM64
