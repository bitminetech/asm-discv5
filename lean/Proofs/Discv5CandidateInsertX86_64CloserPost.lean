import Proofs.Discv5CandidateInsertX86_64CloserReference

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

structure CloserReturned (initial s : Cpu) (index : Nat) : Prop where
  cursor : Cursor initial 31 s
  stackPtr : s.regs.rsp = spillAddress initial 7
  scratchReg : s.regs.r15 = scratch initial
  lookupReg : s.regs.rbx = lookup initial
  nodeReg : s.regs.rbp = node initial
  countReg : s.regs.r13 = initial.mem.readSize .q (countAddress initial)
  indexReg : s.regs.r12 = BitVec.ofNat 64 index
  value : s.regs.rax = Reference.Closer.compare (identifier initial.mem (node initial))
    (identifier initial.mem (slot initial index)) (identifier initial.mem (lookup initial))

theorem closerPost {a : Authority} {initial s : Cpu} {index : Nat} (entry : Entry a initial)
    (inside : index < count initial) (ready : CloserCall initial s index) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) (enteredCloser initial s) trace t ∧
      CloserReturned initial t index ∧ trace.length ≤ 51 ∧
      ∃ events, trace = events.map (closerAccess (closerPC initial.rip)) ∧
        Discv5.Requirements.Closer.X86_64.Completed (enteredCloser initial s) t events := by
  obtain ⟨t, events, complete, trace, output, atResume, stack, preserved, running, bound⟩ := checkedCloser entry inside ready
  obtain ⟨_, frame, _, _⟩ := enter_closer entry ready
  have stable : ambient t = ambient initial := by
    have same := congrArg ambient preserved
    have held : ambient t = ambient (enteredCloser initial s) := by
      simpa [ambient, Discv5.CandidateFind.X86_64.ambient,
        Discv5.Model.Closer.X86_64.Preserves, Discv5.Model.Closer.X86_64.protectedState,
        Discv5.Model.Closer.X86_64.keptRegs] using same
    exact held.trans ready.cursor.stable
  have reg15 := congrArg (fun c : Cpu => c.regs.r15) preserved
  have regbx := congrArg (fun c : Cpu => c.regs.rbx) preserved
  have regbp := congrArg (fun c : Cpu => c.regs.rbp) preserved
  have reg13 := congrArg (fun c : Cpu => c.regs.r13) preserved
  have reg12 := congrArg (fun c : Cpu => c.regs.r12) preserved
  simp only [Discv5.Model.Closer.X86_64.Preserves, Discv5.Model.Closer.X86_64.protectedState,
    Discv5.Model.Closer.X86_64.keptRegs] at reg15 regbx regbp reg13 reg12
  refine ⟨t, _, trace, ⟨⟨atResume, running, preserved.memory.symm ▸ frame, stable⟩,
    stack, reg15.trans ready.scratchReg, regbx.trans ready.lookupReg, regbp.trans ready.nodeReg,
    reg13.trans ready.countReg, reg12.trans ready.indexReg, ?_⟩, by simpa using bound, events, rfl, complete⟩
  rw [closerReference entry inside ready] at output
  exact output

end Discv5.CandidateInsert.X86_64
