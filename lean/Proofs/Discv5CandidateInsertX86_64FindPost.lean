import Proofs.Discv5CandidateInsertX86_64FindFrame

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

structure FindReturned (initial entered s : Cpu) : Prop where
  cursor : Cursor initial 20 s
  stackPtr : s.regs.rsp = spillAddress initial 7
  scratchReg : s.regs.r15 = scratch initial
  lookupReg : s.regs.rbx = lookup initial
  nodeReg : s.regs.rbp = node initial
  value : Discv5.CandidateFind.X86_64.Returned entered s

theorem findPost {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (ready : FindCall initial s) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) (enteredFind initial s) trace t ∧
      FindReturned initial (enteredFind initial s) t ∧
      trace.length ≤ Discv5.CandidateFind.X86_64.bound ∧
      Discv5.CandidateFind.X86_64.Completed (enteredFind initial s) t trace := by
  obtain ⟨t, trace, complete, native, output, atResume, stack, running, saved, childFrame, preserved, bound⟩ := checkedFind entry ready
  obtain ⟨_, frame, _, _⟩ := enter_find entry ready
  have stable : ambient t = ambient initial := preserved.trans ready.cursor.stable
  refine ⟨t, trace, native, ⟨⟨atResume, running, frame.afterFind entry ready childFrame, stable⟩,
    stack, ?_, ?_, ?_, output⟩, bound, complete⟩
  · exact saved.2.2.2.2.2.trans ready.scratchReg
  · exact saved.1.trans ready.lookupReg
  · exact saved.2.1.trans ready.nodeReg

end Discv5.CandidateInsert.X86_64
