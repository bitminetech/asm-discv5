import Proofs.Discv5IPFitsX86_64DecisionGrants

namespace Discv5.IPFits.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

theorem verified_run_granted {g : Grants} {initial : Cpu} (entry : Entry g initial) :
    ∃ final trace, Replay initial.rip (returnPC initial) initial trace final ∧
      final.rip = returnPC initial ∧ final.regs.rax = result initial ∧
      final.regs.rsp = initial.regs.rsp + 8#64 ∧ restoredRegisters initial final ∧
      stableBytes initial final ∧ final.ms = none ∧ trace.length ≤ 236 * slots + 100 ∧ ∀ event ∈ trace, Granted g initial event := by
  by_cases disabled : limitsDisabled initial = true
  · obtain ⟨final, trace, run, pc, value, sp, regs, stable, running, length, granted⟩ := bypass_unlimited_granted entry disabled
    exact ⟨final, trace, run, pc, value, sp, regs, stable, running, by omega, granted⟩
  by_cases lan : bypassLAN initial = true
  · obtain ⟨final, trace, run, pc, value, sp, regs, stable, running, length, granted⟩ := bypass_lan_granted entry lan
    exact ⟨final, trace, run, pc, value, sp, regs, stable, running, by omega, granted⟩
  obtain ⟨s, first, setup, at13, args, state, df, n, grantA⟩ := prepare_trace_granted entry
  obtain ⟨u, second, checked, atGate, argsU, stateU, dfU, m, grantB⟩ := limits_guard_trace_granted entry at13 args state
  have at16 : Cursor initial 16 u := by simpa only [disabled, if_false] using atGate
  obtain ⟨v, third, lanRun, atLAN, argsV, dfV, k, grantC⟩ :=
    candidate_lan_trace_granted X86_64.discv5_ip_lan.equal entry at16 argsU stateU
  have at22 : Cursor initial 22 v := by simpa only [lan, if_false] using atLAN
  obtain ⟨w, fourth, begun, at32, start, dfW, p, grantD⟩ := begin_scan_granted entry at22 argsV
  have clear : w.flags.df = false := (dfW.trans (dfV.trans (dfU.trans df))).trans entry.directionClear
  obtain ⟨x, scan, scanned, at60, scanArgs, _, scanLen, grantE⟩ :=
    scan_loop_granted entry (slots - 1) (by decide : 0 < slots) (by decide) at32 start.loop clear
  have bound := foldl_bounds (policy initial) (candidate initial) initial.regs.rdx initial.regs.rcx
    (slotList initial) (0, 0) (by decide)
  have firstBound : (slotFold initial 0 (0, 0)).1 ≤ slots := by
    have b := bound.1
    simpa [slotFold, slotList] using b
  have secondBound : (slotFold initial 0 (0, 0)).2 ≤ slots := by
    have b := bound.2
    exact Nat.le_trans (by simpa [slotFold, slotList] using b) firstBound
  have tFit : (slotFold initial 0 (0, 0)).1 < 2^64 := by unfold slots at firstBound; omega
  have bFit : (slotFold initial 0 (0, 0)).2 < 2^64 := by unfold slots at secondBound; omega
  obtain ⟨final, tail, finished, pc, value, sp, regs, stable, running, tailLen, grantF⟩ :=
    result_gates_granted entry at60 scanArgs tFit bFit
  have bypass : (policy initial).bypass (candidate initial) = false := by
    rw [bypass_model]
    have d : limitsDisabled initial = false := Bool.eq_false_iff.mpr disabled
    have l : bypassLAN initial = false := Bool.eq_false_iff.mpr lan
    rw [d, l]
    rfl
  have resultEq : result initial = (if within (policy initial) (slotFold initial 0 (0, 0)) then 1 else 0) := by
    have exactBypass : (policy initial).bypass (endpoint initial.mem (candidateBase initial)) = false := bypass
    simp [result, reference, exactBypass, slotFold, slotList, candidate]
  refine ⟨final, _, setup.append (checked.append (lanRun.append (begun.append (scanned.append finished)))),
    pc, value.trans resultEq.symm, sp, regs, stable, running, ?_, ?_⟩
  · simp only [List.length_append, n, m]
    change scan.length ≤ 236 * slots at scanLen
    omega
  · intro event member
    simp only [List.mem_append] at member
    rcases member with h | h | h | h | h | h
    · exact grantA event h
    · exact grantB event h
    · exact grantC event h
    · exact grantD event h
    · exact grantE event h
    · exact grantF event h


theorem completed_grants {g : Grants} {initial final : Cpu} {trace : List Access}
    (entry : Entry g initial) (run : Completed initial final trace) :
    ∀ event ∈ trace, Granted g initial event := by
  obtain ⟨expected, witness, complete, pc, _, _, _, _, _, _, allowed⟩ := verified_run_granted entry
  obtain ⟨rfl, rfl⟩ := complete.unique pc run.1 run.2
  exact allowed

end Discv5.IPFits.X86_64
