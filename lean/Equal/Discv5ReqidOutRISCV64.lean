import Proofs.Discv5ReqidOutRISCV64Public
import Equal.Discv5RLPBytesRISCV64

open Discv5.ReqidOut.RISCV64

theorem RISCV64.discv5_reqid_out.equal : Discv5.Baseline.Equal requirements := by
  have callee := RISCV64.discv5_rlp_bytes.equal
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p s base t trace entry completed
    have run := execution_of_completed callee entry completed
    exact ⟨run.pointer, run.bytes⟩
  · intro p s base t trace entry completed
    have run := execution_of_completed callee entry completed
    exact ⟨completed.2, run.stack, run.saved, run.frame.stable.1⟩
  · intro p s base t trace entry completed
    have run := execution_of_completed callee entry completed
    exact ⟨run.grants, run.frame.stable.2, fun _ out => physical_outside run out⟩
  · intro p s base entry
    obtain ⟨t, trace, run⟩ := run_wrapper callee entry
    exact ⟨t, trace, run.completed, run.bound, fun _ _ other =>
      other.1.unique entry run.completed.1 other.2 run.completed.2⟩
  · intro p s base t trace entry completed
    exact peer_safe (execution_of_completed callee entry completed)
  · intro p base a b af bf ta tb ae be same left right
    exact public_trace callee same (execution_of_completed callee ae left)
      (execution_of_completed callee be right)
  · intro p base a b af bf ta tb ae be same left right
    exact disclosed same (execution_of_completed callee ae left) (execution_of_completed callee be right)
  · intro cost p base a b af bf ta tb ae be same left right
    exact congrArg (time cost) (public_trace callee same (execution_of_completed callee ae left)
      (execution_of_completed callee be right))
  · intro p s base t trace entry completed
    have kept := (execution_of_completed callee entry completed).frame.stable.1
    exact ⟨kept.effects, kept.tags, kept.nondeterminism⟩
