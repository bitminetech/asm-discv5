import Proofs.Discv5CandidateInsertX86_64EqualChecked
import Proofs.Discv5CandidateInsertX86_64Reference

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 4096

private theorem checked_ambient {s t : Cpu}
    (keep : Discv5.Requirements.ByteEqual.X86_64.StableMachineState s t)
    (live : t.ms = none) (old : s.ms = none) : ambient t = ambient s := by
  obtain ⟨_, direction, xmm, mmx, mxcsr, fs, gs, oracle⟩ := keep
  cases s
  cases t
  simp_all [ambient, Discv5.CandidateFind.X86_64.ambient]

structure EqualReturned (initial s : Cpu) : Prop where
  cursor : Cursor initial 15 s
  stackPtr : s.regs.rsp = spillAddress initial 7
  scratchReg : s.regs.r15 = scratch initial
  lookupReg : s.regs.rbx = lookup initial
  nodeReg : s.regs.rbp = node initial
  value : s.regs.rax = if identifier initial.mem (localId initial) = identifier initial.mem (node initial) then 1 else 0

theorem blend_length (base : Address) (sites : List CalleeSite) (reads : List DataRead) :
    (blend base sites reads).length = sites.length := by
  induction sites generalizing reads with
  | nil => rfl
  | cons site sites ih =>
    by_cases h : readsAt site <;> simp [blend, h, ih]

theorem equalPost {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (ready : EqualCall initial s) :
    ∃ t sites, NativeTrace initial.rip (continuation initial) (enteredEqual initial s)
      (blend (equalPC initial.rip) sites (Discv5.Model.ByteEqual.X86_64.dataReads (enteredEqual initial s) sites)) t ∧
      EqualReturned initial t ∧ sites.length ≤ 295 ∧
      Discv5.Requirements.ByteEqual.X86_64.Completed (enteredEqual initial s) t sites := by
  obtain ⟨t, sites, complete, trace, output, atResume, stack, saved, stable⟩ := checkedEqual entry ready
  obtain ⟨_, frame, _, _⟩ := enter_equal entry ready
  have checked := checkedEqualEntry entry ready
  have running := (X86_64.discv5_equal.equal.memorySafety a.toAuthority (enteredEqual initial s) checked).1 t sites complete.1 |>.2
  have enteredLive : (enteredEqual initial s).ms = none := ready.cursor.live
  have old : ambient (enteredEqual initial s) = ambient initial := ready.cursor.stable
  have stable' : ambient t = ambient initial := (checked_ambient stable running enteredLive).trans old
  have result : t.regs.rax = if identifier initial.mem (localId initial) = identifier initial.mem (node initial) then 1 else 0 := by
    unfold Discv5.Requirements.ByteEqual.X86_64.referenceResult Discv5.Requirements.ByteEqual.X86_64.left
      Discv5.Requirements.ByteEqual.X86_64.right Discv5.Requirements.ByteEqual.X86_64.count at output
    rw [show (enteredEqual initial s).regs.rdi = _ from ready.left,
      show (enteredEqual initial s).regs.rsi = _ from ready.right,
      show (enteredEqual initial s).regs.rdx = _ from ready.length] at output
    have leftId : identifier (enteredEqual initial s).mem (localId initial) = identifier initial.mem (localId initial) :=
      identifier_bytes.mpr (fun i hi => frame.outside.localByte entry i hi)
    have rightId : identifier (enteredEqual initial s).mem (node initial) = identifier initial.mem (node initial) :=
      identifier_bytes.mpr (fun i hi => frame.outside.nodeByte entry i hi)
    simp only [show (32#64).toNat = 32 by decide] at output
    rw [compare_id, leftId, rightId] at output
    exact output
  have stepsBound := (X86_64.discv5_equal.equal.termination a.toAuthority (enteredEqual initial s) checked).2 t sites complete.1
  have steps : sites.length ≤ 295 := by
    simpa [Discv5.Requirements.ByteEqual.X86_64.retirementBudget, Discv5.Requirements.ByteEqual.X86_64.count,
      show (enteredEqual initial s).regs.rdx = 32#64 from ready.length] using stepsBound
  refine ⟨t, sites, trace, ⟨?_, stack, ?_, ?_, ?_, result⟩, steps, complete⟩
  · exact ⟨atResume, running, stable.1.symm ▸ frame, stable'⟩
  · exact saved.2.2.2.2.2.trans ready.scratchReg
  · exact saved.1.trans ready.lookupReg
  · exact saved.2.1.trans ready.nodeReg

end Discv5.CandidateInsert.X86_64
