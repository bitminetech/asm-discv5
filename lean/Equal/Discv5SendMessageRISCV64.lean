import Requirements.Discv5SendMessageRISCV64

namespace RISCV64.discv5_send_message
open Discv5.Baseline Discv5.SendMessage Discv5.SendMessage.RISCV64

theorem equal : Equal Discv5.SendMessage.RISCV64.requirements where
  reference := by
    intro p l i code c s g es t run
    exact (correct g.call run).2.2
  abi := by
    intro p l i code c s g es t run
    exact (correct g.call run).2.1
  memorySafety := by
    refine ⟨links,?_⟩
    intro p l i code c s g es t run
    exact protection g run
  termination := by
    intro p l i code c s g
    obtain ⟨t,es,run,_⟩ := run_whole g.call
    exact ⟨⟨es,t,run⟩,fun _ _ path => execution_budget g.call path⟩
  concurrency := by
    intro p l i code c s g es t run
    exact race_free g run
  publicTrace := by
    intro p l i k code c d s u g h same es fs t v left right
    exact public_trace g.call h.call same left right
  disclosure := by
    intro p l i k code c d s u g h same es fs t v left right
    exact disclose same.choices (correct g.call left).2.2 (correct h.call right).2.2
  timing := by
    intro p l i k code c d s u g h same es fs t v left right
    exact public_cost g.call h.call same left right
  effects := by
    intro p l i code c s g es t run
    have result := correct g.call run
    exact ⟨account g.call.origin.v result.2.2,result.1⟩

end RISCV64.discv5_send_message
