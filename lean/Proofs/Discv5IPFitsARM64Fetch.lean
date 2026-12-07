import Proofs.Discv5IPFitsARM64Functional

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline

/-- A reported retirement identifies an executable, aligned instruction fetch from the
actual state reached after its preceding retirements. -/
theorem Replay.fetch_for_event {base stop : Address} {initial final : State} {trace : List Access}
    (run : Replay base stop initial trace final) (n : Nat) (within : n < trace.length) :
    ∃ head suffix current next instruction,
      head.length = n ∧ trace = head ++ trace[n] :: suffix ∧
      Replay base stop initial head current ∧ Replay base stop next suffix final ∧
      current.status = .Running ∧ current.pc ≠ stop ∧
      (program base).fetchMem current.mem current.pc = some instruction ∧
      LinkedInstruction instruction ∧ current.pc.toNat % 4 = 0 ∧ current.mem.canExec current.pc 4 = true ∧
      observe current instruction = trace[n] ∧ next = (program base).evalInst instruction current := by
  induction run generalizing n with
  | done => simp at within
  | @next s t instruction tail running inside fetched allowed replay ih =>
    cases n with
    | zero =>
      have grants : s.pc.toNat % 4 = 0 ∧ s.mem.canExec s.pc 4 = true := by
        by_cases aligned : s.pc.toNat % 4 = 0
        · by_cases executable : s.mem.canExec s.pc 4 = true
          · exact ⟨aligned, executable⟩
          · simp [Program.fetchMem, aligned, executable] at fetched
        · simp [Program.fetchMem, aligned] at fetched
      exact ⟨[], tail, s, (program base).evalInst instruction s, instruction,
        rfl, rfl, .done _, replay, running, inside, fetched, allowed, grants.1, grants.2, rfl, rfl⟩
    | succ n =>
      have rest : n < tail.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using within
      obtain ⟨head, suffix, current, after, op, prefixLen, traceEq, before, afterRun,
        live, openPC, opcode, member, aligned, executable, effect, post⟩ := ih n rest
      refine ⟨observe s instruction :: head, suffix, current, after, op, by simp [prefixLen],
        ?_, .next running inside fetched allowed before, afterRun, live, openPC, opcode, member, aligned, executable, effect, post⟩
      simp only [List.cons_append, List.getElem_cons_succ]
      exact congrArg (observe s instruction :: ·) traceEq

end Discv5.IPFits.ARM64
