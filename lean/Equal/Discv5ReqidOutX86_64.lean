import Proofs.Discv5ReqidOutX86_64Public
import Equal.Discv5RLPBytesX86_64

open Discv5.ReqidOut.X86_64

theorem X86_64.discv5_reqid_out.equal : Discv5.Baseline.Equal requirements := by
  have callee := X86_64.discv5_rlp_bytes.equal
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro auth s t trace entry completed
    have run := execution_of_completed callee entry completed
    exact ⟨run.pointer, run.bytes⟩
  · intro auth s t trace entry completed
    have run := execution_of_completed callee entry completed
    obtain ⟨bx, bp, r12, r13, r14, r15⟩ := run.registers
    have df := congrArg (fun x : X86.Cpu => x.flags.df) run.stable
    exact ⟨completed.2.1, run.stack, bx, bp, r12, r13, r14, r15, df⟩
  · intro auth s t trace entry completed
    have run := execution_of_completed callee entry completed
    exact ⟨run.grants, fun a out stack => run.frame a stack out⟩
  · intro auth s entry
    obtain ⟨t, trace, run⟩ := execute callee entry
    exact ⟨t, trace, run.completed, run.bound, fun _ _ other =>
      Replay.first_unique other.1 run.completed.1 other.2.1 run.completed.2.1⟩
  · intro auth s t trace entry completed
    exact peer_safe (execution_of_completed callee entry completed)
  · intro au bu a b af bf ta tb ae be same left right
    exact public_trace callee same (execution_of_completed callee ae left)
      (execution_of_completed callee be right)
  · intro au bu a b af bf ta tb ae be same left right
    exact disclosed same (execution_of_completed callee ae left) (execution_of_completed callee be right)
  · intro cost au bu a b af bf ta tb ae be same left right
    exact congrArg (time cost) (public_trace callee same (execution_of_completed callee ae left)
      (execution_of_completed callee be right))
  · intro auth s t trace entry completed
    have run := execution_of_completed callee entry completed
    have fs := congrArg X86.Cpu.fsBase run.stable
    have gs := congrArg X86.Cpu.gsBase run.stable
    exact ⟨completed.2.2, fs, gs⟩
