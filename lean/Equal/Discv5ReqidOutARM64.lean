import Proofs.Discv5ReqidOutARM64Public
import Equal.Discv5RLPBytesARM64

open Discv5.ReqidOut.ARM64

theorem ARM64.discv5_reqid_out.equal : Discv5.Baseline.Equal requirements := by
  have callee := ARM64.discv5_rlp_bytes.equal
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t trace entry completed
    exact reference_result entry (execution_of_completed callee entry completed)
  · intro s t trace entry completed
    have kept := (execution_of_completed callee entry completed).restored
    exact ⟨kept.returnPC, kept.stack, kept.registers⟩
  · intro s t trace entry completed
    have run := execution_of_completed callee entry completed
    exact ⟨run.grants, outside_frame entry run⟩
  · intro s entry
    obtain ⟨t, trace, run⟩ := execute callee entry
    have steps := run.completed.1.native
    exact ⟨t, trace, run.completed, run.bound, steps, fun _ other returned =>
      first_native_unique other steps returned run.restored.returnPC⟩
  · intro s t trace entry completed
    exact peer_safe entry (execution_of_completed callee entry completed)
  · intro a b af bf ta tb ae be same left right
    exact public_trace callee same (execution_of_completed callee ae left)
      (execution_of_completed callee be right)
  · intro a b af bf ta tb ae be same left right
    exact disclosed ae be same (execution_of_completed callee ae left)
      (execution_of_completed callee be right)
  · intro cost a b af bf ta tb ae be same left right
    exact congrArg (time cost) (public_trace callee same (execution_of_completed callee ae left)
      (execution_of_completed callee be right))
  · intro s t trace entry completed
    exact effects_of_execution (execution_of_completed callee entry completed)
