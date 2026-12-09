import Proofs.Discv5IPFitsX86_64FinishGrants

namespace Discv5.IPFits.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 6500

theorem accept_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial) (cursor : Cursor initial 72 s) :
    ∃ final trace, Replay initial.rip (returnPC initial) s trace final ∧ final.rip = returnPC initial ∧
      final.regs.rax = 1#64 ∧ final.regs.rsp = initial.regs.rsp + 8#64 ∧
      restoredRegisters initial final ∧ stableBytes initial final ∧ final.ms = none ∧ trace.length = 9 ∧ ∀ event ∈ trace, Granted g initial event := by
  let ready := (s.setReg .d .rax 1).setRip (sitePC initial.rip 73)
  have move : step (instructionAt 72) s = ready := by
    rw [show instructionAt 72 = ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ from rfl,
      step_mov_reg_imm .d .rax 1 cursor.live, cursor.here, next_pc _ 72 73 5 (by decide)]
    rfl
  have run := cursor.retireAt entry move
  have at73 : Cursor initial 73 ready := cursor.keep rfl rfl rfl rfl
  obtain ⟨tail, returned, length, registers, sp, rax, stable, running, grant⟩ := finish_granted entry at73
  refine ⟨_, _, run.append returned, rfl, rax.trans rfl, sp, registers, stable, running, ?_, ?_⟩
  · simp [length]
  · have moveGrant : Granted g initial (observe s (instructionAt 72)) := by
      change Granted g initial ⟨s.rip, 5, none, none⟩
      rw [cursor.here]
      exact no_data_grant entry 72
    intro event member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with h | h
    · exact h ▸ moveGrant
    · exact grant event h

theorem bypass_unlimited_granted {g : Grants} {initial : Cpu} (entry : Entry g initial)
    (disabled : limitsDisabled initial = true) :
    ∃ final trace, Replay initial.rip (returnPC initial) initial trace final ∧ final.rip = returnPC initial ∧
      final.regs.rax = result initial ∧ final.regs.rsp = initial.regs.rsp + 8#64 ∧
      restoredRegisters initial final ∧ stableBytes initial final ∧ final.ms = none ∧ trace.length = 25 ∧ ∀ event ∈ trace, Granted g initial event := by
  obtain ⟨s, first, prepared, at13, args, state, _, n, grantA⟩ := prepare_trace_granted entry
  obtain ⟨u, middle, checked, atGate, _, _, _, k, grantB⟩ := limits_guard_trace_granted entry at13 args state
  have at72 : Cursor initial 72 u := by simpa only [disabled, if_true] using atGate
  obtain ⟨final, last, returned, pc, rax, sp, saved, stable, running, m, grantC⟩ := accept_granted entry at72
  have bypass : (policy initial).bypass (candidate initial) = true := by
    have noLimits : ((policy initial).tableLimit == 0 && (policy initial).bucketLimit == 0) = true := by
      rw [Bool.and_comm]
      exact disabled
    simp only [Policy.bypass, noLimits, Bool.true_or]
  have expected : result initial = 1 := by
    change reference (policy initial) (candidate initial) _ _ _ = _
    simp [reference, bypass]
  refine ⟨final, _, prepared.append (checked.append returned), pc, rax.trans expected.symm,
    sp, saved, stable, running, by simp [n, k, m], ?_⟩
  intro event member
  simp only [List.mem_append] at member
  rcases member with h | h | h
  · exact grantA event h
  · exact grantB event h
  · exact grantC event h

theorem bypass_lan_granted {g : Grants} {initial : Cpu} (entry : Entry g initial)
    (exempt : bypassLAN initial = true) :
    ∃ final trace, Replay initial.rip (returnPC initial) initial trace final ∧
      final.rip = returnPC initial ∧ final.regs.rax = result initial ∧
      final.regs.rsp = initial.regs.rsp + 8#64 ∧ restoredRegisters initial final ∧
      stableBytes initial final ∧ final.ms = none ∧ trace.length ≤ 63 ∧ ∀ event ∈ trace, Granted g initial event := by
  by_cases disabled : limitsDisabled initial = true
  · obtain ⟨final, trace, run, pc, value, sp, regs, stable, running, length, grants⟩ := bypass_unlimited_granted entry disabled
    exact ⟨final, trace, run, pc, value, sp, regs, stable, running, by omega, grants⟩
  · obtain ⟨s, first, setup, at13, args, state, _, n, grantA⟩ := prepare_trace_granted entry
    obtain ⟨u, middle, checked, atGate, argsU, stateU, _, k, grantB⟩ := limits_guard_trace_granted entry at13 args state
    have at16 : Cursor initial 16 u := by simpa only [disabled, if_false] using atGate
    obtain ⟨v, lanTrace, lanRun, atBranch, _, _, bound, grantC⟩ :=
      candidate_lan_trace_granted X86_64.discv5_ip_lan.equal entry at16 argsU stateU
    have at72 : Cursor initial 72 v := by simpa only [exempt, if_true] using atBranch
    obtain ⟨final, tail, returned, pc, value, sp, regs, stable, running, m, grantD⟩ := accept_granted entry at72
    have bypass : (policy initial).bypass (candidate initial) = true := by
      change (((policy initial).tableLimit == 0 && (policy initial).bucketLimit == 0) ||
        bypassLAN initial) = true
      simp only [exempt, Bool.or_true]
    have expected : result initial = 1 := by
      change reference (policy initial) (candidate initial) _ _ _ = _
      simp [reference, bypass]
    refine ⟨final, _, setup.append (checked.append (lanRun.append returned)), pc,
      value.trans expected.symm, sp, regs, stable, running, ?_, ?_⟩
    · simp only [List.length_append, n, k, m]
      omega
    · intro event member
      simp only [List.mem_append] at member
      rcases member with h | h | h | h
      · exact grantA event h
      · exact grantB event h
      · exact grantC event h
      · exact grantD event h

end Discv5.IPFits.X86_64
