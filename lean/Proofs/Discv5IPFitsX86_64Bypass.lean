import Proofs.Discv5IPFitsX86_64Finish
import Proofs.Discv5IPFitsX86_64Limits

namespace Discv5.IPFits.X86_64

open X86

set_option maxRecDepth 5000

theorem accept {g : Grants} {initial s : Cpu} (entry : Entry g initial) (cursor : Cursor initial 72 s) :
    ∃ final trace, Replay initial.rip (returnPC initial) s trace final ∧ final.rip = returnPC initial ∧
      final.regs.rax = 1#64 ∧ final.regs.rsp = initial.regs.rsp + 8#64 ∧
      restoredRegisters initial final ∧ stableBytes initial final ∧ final.ms = none ∧ trace.length = 9 := by
  let ready := (s.setReg .d .rax 1).setRip (sitePC initial.rip 73)
  have move : step (instructionAt 72) s = ready := by
    rw [show instructionAt 72 = ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ from rfl,
      step_mov_reg_imm .d .rax 1 cursor.live, cursor.here, next_pc _ 72 73 5 (by decide)]
    rfl
  have run := cursor.retireAt entry move
  have at73 : Cursor initial 73 ready := cursor.keep rfl rfl rfl rfl
  obtain ⟨tail, returned, length, registers, sp, rax, stable, running⟩ := finish entry at73
  refine ⟨_, _, run.append returned, rfl, rax.trans rfl, sp, registers, stable, running, ?_⟩
  simp [length]

/-- The fast path with both limits disabled follows the linked executable through
its first return and restores the six saved registers and public stack pointer. -/
theorem bypass_unlimited {g : Grants} {initial : Cpu} (entry : Entry g initial)
    (disabled : limitsDisabled initial = true) :
    ∃ final trace, Replay initial.rip (returnPC initial) initial trace final ∧ final.rip = returnPC initial ∧
      final.regs.rax = result initial ∧ final.regs.rsp = initial.regs.rsp + 8#64 ∧
      restoredRegisters initial final ∧ stableBytes initial final ∧ final.ms = none ∧ trace.length = 25 := by
  obtain ⟨s, first, prepared, at13, args, state, _, n⟩ := prepare entry
  obtain ⟨u, middle, checked, atGate, _, _, _, k⟩ := limits_guard entry at13 args state
  have at72 : Cursor initial 72 u := by simpa only [disabled, if_true] using atGate
  obtain ⟨final, last, returned, pc, rax, sp, saved, stable, running, m⟩ := accept entry at72
  have bypass : (policy initial).bypass (candidate initial) = true := by
    have noLimits : ((policy initial).tableLimit == 0 && (policy initial).bucketLimit == 0) = true := by
      rw [Bool.and_comm]
      exact disabled
    simp only [Policy.bypass, noLimits, Bool.true_or]
  have expected : result initial = 1 := by
    change reference (policy initial) (candidate initial) _ _ _ = _
    simp [reference, bypass]
  exact ⟨final, _, prepared.append (checked.append returned), pc, rax.trans expected.symm,
    sp, saved, stable, running, by simp [n, k, m]⟩

end Discv5.IPFits.X86_64
