import Proofs.Discv5ShellSendARM64WindowsEffects

namespace Discv5.ShellSend.ARM64.Windows

open Arm64 Discv5.Baseline

theorem prove : Equal requirements where
  reference := by
    intro sendAPI errorAPI table socket act env s t trace effects entry boundary finished
    have facts := complete entry boundary finished
    refine ⟨publishedEvent socket act env.completion, facts.output, ?_⟩
    rw [facts.status]
    exact facts.result
  abi := by
    intro sendAPI errorAPI table socket act env s t trace effects entry boundary finished
    have facts := complete entry boundary finished
    exact ⟨facts.live, finished.choose_spec.2, facts.stack, facts.registers, facts.ambient⟩
  memorySafety := by
    intro sendAPI errorAPI table socket act env s t trace effects entry boundary finished
    have facts := complete entry boundary finished
    exact ⟨fun e member => traceGranted entry env.completion e (facts.traceEq ▸ member), facts.memory⟩
  termination := by
    intro sendAPI errorAPI table socket act env s entry boundary
    obtain ⟨t, trace, effects, finished, facts⟩ := produce entry boundary
    have bound := facts.traceEq.symm ▸ upperCost sendAPI errorAPI socket act env.completion s
    exact ⟨t, trace, effects, finished, bound, fun _ _ _ other => finishedUnique entry other finished,
      fun _ _ _ _ part => Nat.le_trans (prefixBound entry part finished) bound⟩
  concurrency := ⟨callerConcurrency, childConcurrency⟩
  publicTrace := by
    intro sendAPI errorAPI table replacement socket other act next env otherEnv s u t v trace alternate effects effects'
      entry entry' boundary boundary' pub finished finished'
    have a := complete entry boundary finished
    have b := complete entry' boundary' finished'
    exact a.traceEq.trans ((tracePublic entry entry' boundary boundary' pub).trans b.traceEq.symm)
  disclosure := by
    intro sendAPI errorAPI table replacement socket other act next env otherEnv s u t v trace alternate effects effects'
      entry entry' boundary boundary' pub finished finished'
    have a := complete entry boundary finished
    have b := complete entry' boundary' finished'
    exact ⟨a.status.trans b.status.symm, _, a.output, (eventPublic pub).symm ▸ b.output, a.memory, b.memory⟩
  timing := by
    intro cost sendAPI errorAPI table replacement socket other act next env otherEnv s u t v trace alternate effects effects'
      entry entry' boundary boundary' pub finished finished'
    have a := complete entry boundary finished
    have b := complete entry' boundary' finished'
    rw [a.traceEq, b.traceEq, tracePublic entry entry' boundary boundary' pub]
  effects := by
    intro sendAPI errorAPI table socket act env s t trace effects entry boundary finished
    exact delivered entry boundary finished entry.owns

end Discv5.ShellSend.ARM64.Windows

theorem ARM64.Windows.discv5_shell_send.equal :
    Discv5.Baseline.Equal Discv5.ShellSend.ARM64.Windows.requirements :=
  Discv5.ShellSend.ARM64.Windows.prove
