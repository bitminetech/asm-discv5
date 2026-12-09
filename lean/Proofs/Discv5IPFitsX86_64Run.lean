import Proofs.Discv5IPFitsX86_64Decision
import Proofs.Discv5IPFitsX86_64LANBypass

namespace Discv5.IPFits.X86_64

open X86

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

theorem bypass_model (s : Cpu) :
    (policy s).bypass (candidate s) = (limitsDisabled s || bypassLAN s) := by
  unfold Policy.bypass limitsDisabled bypassLAN
  rw [Bool.and_comm ((policy s).tableLimit == 0)]

theorem verified_run {g : Grants} {initial : Cpu} (entry : Entry g initial) :
    ∃ final trace, Replay initial.rip (returnPC initial) initial trace final ∧
      final.rip = returnPC initial ∧ final.regs.rax = result initial ∧
      final.regs.rsp = initial.regs.rsp + 8#64 ∧ restoredRegisters initial final ∧
      stableBytes initial final ∧ final.ms = none ∧ trace.length ≤ 236 * slots + 100 := by
  by_cases disabled : limitsDisabled initial = true
  · obtain ⟨final, trace, run, pc, value, sp, regs, stable, running, length⟩ := bypass_unlimited entry disabled
    exact ⟨final, trace, run, pc, value, sp, regs, stable, running, by omega⟩
  by_cases lan : bypassLAN initial = true
  · obtain ⟨final, trace, run, pc, value, sp, regs, stable, running, length⟩ := bypass_lan entry lan
    exact ⟨final, trace, run, pc, value, sp, regs, stable, running, by omega⟩
  obtain ⟨s, first, setup, at13, args, state, df, n⟩ := prepare entry
  obtain ⟨u, second, checked, atGate, argsU, stateU, dfU, m⟩ := limits_guard entry at13 args state
  have at16 : Cursor initial 16 u := by simpa only [disabled, if_false] using atGate
  obtain ⟨v, third, lanRun, atLAN, argsV, dfV, k⟩ :=
    candidate_lan X86_64.discv5_ip_lan.equal entry at16 argsU stateU
  have at22 : Cursor initial 22 v := by simpa only [lan, if_false] using atLAN
  obtain ⟨w, fourth, begun, at32, start, dfW, p⟩ := begin_scan entry at22 argsV
  have clear : w.flags.df = false := (dfW.trans (dfV.trans (dfU.trans df))).trans entry.directionClear
  obtain ⟨x, scan, scanned, at60, scanArgs, _, scanLen⟩ :=
    scan_loop entry (slots - 1) (by decide : 0 < slots) (by decide) at32 start.loop clear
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
  obtain ⟨final, tail, finished, pc, value, sp, regs, stable, running, tailLen⟩ :=
    result_gates entry at60 scanArgs tFit bFit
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
    pc, value.trans resultEq.symm, sp, regs, stable, running, ?_⟩
  simp only [List.length_append, n, m]
  change scan.length ≤ 236 * slots at scanLen
  omega

theorem Replay.prefix {base stop : Val} {s t u : Cpu} {events head : List Access}
    (complete : Replay base stop s events t) (returned : t.rip = stop)
    (partialRun : Replay base stop s head u) :
    ∃ tail, events = head ++ tail ∧ Replay base stop u tail t := by
  induction complete generalizing u head with
  | done =>
    cases partialRun with
    | done => exact ⟨[], rfl, .done _⟩
    | next _ before _ _ => exact (before returned).elim
  | next running inside op rest ih =>
    cases partialRun with
    | done => exact ⟨_, rfl, .next running inside op rest⟩
    | next _ _ op' rest' =>
      cases Option.some.inj (op.symm.trans op')
      obtain ⟨tail, traceEq, suffix⟩ := ih returned rest'
      exact ⟨tail, congrArg (List.cons _) traceEq, suffix⟩

theorem completed_result {g : Grants} {initial final : Cpu} {trace : List Access} (entry : Entry g initial)
    (run : Replay initial.rip (returnPC initial) initial trace final) (returned : final.rip = returnPC initial) :
    final.regs.rax = result initial ∧ final.regs.rsp = initial.regs.rsp + 8#64 ∧
      restoredRegisters initial final ∧ stableBytes initial final ∧ final.ms = none ∧ trace.length ≤ 236 * slots + 100 := by
  obtain ⟨expected, witness, complete, pc, value, sp, regs, stable, running, bound⟩ := verified_run entry
  obtain ⟨rfl, rfl⟩ := complete.unique pc run returned
  exact ⟨value, sp, regs, stable, running, bound⟩

theorem terminating {g : Grants} {initial : Cpu} (entry : Entry g initial) :
    ∃ final trace, Replay initial.rip (returnPC initial) initial trace final ∧
      final.rip = returnPC initial ∧ trace.length ≤ 236 * slots + 100 ∧
      (∀ other observed, Replay initial.rip (returnPC initial) initial observed other →
        other.rip = returnPC initial → other = final ∧ observed = trace) ∧
      (∀ mid observed, Replay initial.rip (returnPC initial) initial observed mid → observed.length ≤ trace.length) := by
  obtain ⟨final, trace, complete, pc, _, _, _, _, _, bound⟩ := verified_run entry
  refine ⟨final, trace, complete, pc, bound, ?_, ?_⟩
  · intro other observed replayed returned
    exact replayed.unique returned complete pc
  · intro mid observed replayed
    obtain ⟨tail, order, _⟩ := complete.prefix pc replayed
    rw [order, List.length_append]
    omega

end Discv5.IPFits.X86_64
