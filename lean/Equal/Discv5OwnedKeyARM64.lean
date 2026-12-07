import Proofs.Discv5OwnedKeyARM64Public
import Equal.Discv5ByteEqualARM64

open Discv5.OwnedKey.ARM64

theorem ARM64.discv5_owned_key.equal : Discv5.Baseline.Equal requirements := by
  have callee := ARM64.discv5_equal.equal
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t obs entry completed
    exact (execution_of_completed callee entry completed).result
  · intro s t obs entry completed
    have kept := (execution_of_completed callee entry completed).restored
    exact ⟨kept.returnPC, kept.stack, kept.registers⟩
  · intro s t obs entry completed
    have run := execution_of_completed callee entry completed
    exact ⟨run.grants, outside_frame entry run⟩
  · intro s entry
    obtain ⟨t, run⟩ := execute callee entry
    have steps := run.completed.1.native
    exact ⟨t, _, run.completed, run.bound, steps, fun _ other returned =>
      first_native_unique other steps returned run.restored.returnPC⟩
  · intro s t obs entry completed
    exact peer_safe entry (execution_of_completed callee entry completed)
  · intro a b af bf ta tb ae be same left right
    exact public_trace same (execution_of_completed callee ae left) (execution_of_completed callee be right)
  · intro a b af bf ta tb ae be same left right
    exact disclosed same (execution_of_completed callee ae left) (execution_of_completed callee be right)
  · intro cost a b af bf ta tb ae be same left right
    exact congrArg (time cost) (public_trace same (execution_of_completed callee ae left)
      (execution_of_completed callee be right))
  · intro s t obs entry completed
    exact effects_of_execution (execution_of_completed callee entry completed)
