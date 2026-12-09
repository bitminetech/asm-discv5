import Proofs.Discv5IPFitsX86_64Candidate
import Equal.Discv5IPLANX86_64

namespace Discv5.IPFits.X86_64

open X86

/-- When LAN addresses are exempted, the linked helper accepts the candidate. -/
theorem bypass_lan {g : Grants} {initial : Cpu} (entry : Entry g initial)
    (exempt : bypassLAN initial = true) :
    ∃ final trace, Replay initial.rip (returnPC initial) initial trace final ∧
      final.rip = returnPC initial ∧ final.regs.rax = result initial ∧
      final.regs.rsp = initial.regs.rsp + 8#64 ∧ restoredRegisters initial final ∧
      stableBytes initial final ∧ final.ms = none ∧ trace.length ≤ 63 := by
  by_cases disabled : limitsDisabled initial = true
  · obtain ⟨final, trace, run, pc, value, sp, regs, stable, running, length⟩ := bypass_unlimited entry disabled
    exact ⟨final, trace, run, pc, value, sp, regs, stable, running, by omega⟩
  · obtain ⟨s, first, setup, at13, args, state, _, n⟩ := prepare entry
    obtain ⟨u, middle, checked, atGate, argsU, stateU, _, k⟩ := limits_guard entry at13 args state
    have at16 : Cursor initial 16 u := by simpa only [disabled, if_false] using atGate
    obtain ⟨v, lanTrace, lanRun, atBranch, _, _, bound⟩ :=
      candidate_lan X86_64.discv5_ip_lan.equal entry at16 argsU stateU
    have at72 : Cursor initial 72 v := by simpa only [exempt, if_true] using atBranch
    obtain ⟨final, tail, returned, pc, value, sp, regs, stable, running, m⟩ := accept entry at72
    have bypass : (policy initial).bypass (candidate initial) = true := by
      change (((policy initial).tableLimit == 0 && (policy initial).bucketLimit == 0) ||
        bypassLAN initial) = true
      simp only [exempt, Bool.or_true]
    have expected : result initial = 1 := by
      change reference (policy initial) (candidate initial) _ _ _ = _
      simp [reference, bypass]
    refine ⟨final, _, setup.append (checked.append (lanRun.append returned)), pc,
      value.trans expected.symm, sp, regs, stable, running, ?_⟩
    simp only [List.length_append, n, k, m]
    omega

end Discv5.IPFits.X86_64
