import Proofs.Discv5MsgFinishRISCV64Public
import Equal.Discv5RLPHeaderRISCV64
import Equal.Discv5CopyRISCV64

namespace RISCV64.discv5_msg_finish

open LeanRV64D Discv5.Baseline Discv5.MsgFinish.RISCV64

set_option maxRecDepth 14000

theorem equal : Equal requirements where
  reference := by
    intro p s base t trace entry completed
    exact reference_result entry
      (execution_of_completed RISCV64.discv5_rlp_header.equal RISCV64.discv5_copy.equal entry completed).memory
  abi := by
    intro p s base t trace entry completed
    have final := execution_of_completed RISCV64.discv5_rlp_header.equal RISCV64.discv5_copy.equal entry completed
    exact ⟨completed.2, final.stack, final.registers, final.frame.stable.1⟩
  memorySafety := by
    intro p s base t trace entry completed
    have final := execution_of_completed RISCV64.discv5_rlp_header.equal RISCV64.discv5_copy.equal entry completed
    exact ⟨final.granted, final.frame.stable.2, final.frame.outside⟩
  termination := by
    intro p s base entry
    obtain ⟨t, trace, run⟩ := complete_call RISCV64.discv5_rlp_header.equal RISCV64.discv5_copy.equal entry
    refine ⟨t, trace, run.completed, run.bounded, ?_, ?_⟩
    · intro u observations completed
      exact completed.1.unique entry run.completed.1 completed.2 run.completed.2
    · intro u observations replay
      obtain ⟨suffix, events, _⟩ := run.completed.1.prefix entry run.completed.2 replay
      rw [events, List.length_append]
      omega
  concurrency := by
    constructor
    · intro p s base t trace entry completed peer independent
      exact peer_safe (execution_of_completed RISCV64.discv5_rlp_header.equal RISCV64.discv5_copy.equal entry completed)
        peer independent
    · intro p s base t trace vs entry completed peers peerEntry
      obtain ⟨pin, tagSame, payloadSame⟩ := peer_input entry peers
      have left := execution_of_completed RISCV64.discv5_rlp_header.equal RISCV64.discv5_copy.equal entry completed
      obtain ⟨u, observations, right⟩ := complete_call RISCV64.discv5_rlp_header.equal RISCV64.discv5_copy.equal peerEntry
      have traceEq := public_trace RISCV64.discv5_rlp_header.equal pin left right
      obtain ⟨destEq, sizeEq, bytesEq⟩ := output_public pin tagSame payloadSame
      refine ⟨u, traceEq.symm ▸ right.completed, ?_, ?_⟩
      · rw [reference_result entry left.memory, destEq, sizeEq, reference_result peerEntry right.memory]
        exact bytesEq
      · intro physical outside
        apply right.frame.outside physical
        rintro ⟨a, owned, eq⟩
        apply outside
        refine ⟨a, ?_, eq⟩
        have stackEq : stack s = stack (applyWrites s vs) := by unfold stack; rw [pin.sp]
        have outputEq : output s = output (applyWrites s vs) := by unfold output; rw [destEq, pin.length]
        rwa [stackEq, outputEq]
  publicTrace := by
    intro p base a b af bf ta tb ae be same ac bc
    exact public_trace RISCV64.discv5_rlp_header.equal same
      (execution_of_completed RISCV64.discv5_rlp_header.equal RISCV64.discv5_copy.equal ae ac)
      (execution_of_completed RISCV64.discv5_rlp_header.equal RISCV64.discv5_copy.equal be bc)
  disclosure := by
    intro p base a b af bf ta tb ae be same tags bytes ac bc
    have left := execution_of_completed RISCV64.discv5_rlp_header.equal RISCV64.discv5_copy.equal ae ac
    have right := execution_of_completed RISCV64.discv5_rlp_header.equal RISCV64.discv5_copy.equal be bc
    exact (reference_result ae left.memory).trans
      ((output_public same tags bytes).2.2.trans (reference_result be right.memory).symm)
  timing := by
    intro cost p base a b af bf ta tb ae be same ac bc
    apply congrArg (time cost)
    exact public_trace RISCV64.discv5_rlp_header.equal same
      (execution_of_completed RISCV64.discv5_rlp_header.equal RISCV64.discv5_copy.equal ae ac)
      (execution_of_completed RISCV64.discv5_rlp_header.equal RISCV64.discv5_copy.equal be bc)
  effects := by
    intro p s base t trace entry completed
    have kept := (execution_of_completed RISCV64.discv5_rlp_header.equal RISCV64.discv5_copy.equal entry completed).frame.stable.1
    exact ⟨kept.effects, kept.tags, kept.nondeterminism, kept.registers .cur_privilege rfl⟩

end RISCV64.discv5_msg_finish
