
import Proofs.Discv5ShellReceiveX86_64LinuxDeterminism

namespace Discv5.ShellReceive.X86_64.Linux

open X86

set_option maxRecDepth 4096

theorem endpoint_prefix {base stop : Val} {start mid final : Cpu}
    {before full : List Discv5.Action.X86_64.Access}
    (pre : Discv5.ShellEndpoint.X86_64.Segment .linux base stop start before mid)
    (run : Discv5.ShellEndpoint.X86_64.Completed .linux base stop start full final) :
    ∃ suffix, full = before ++ suffix ∧
      Discv5.ShellEndpoint.X86_64.Completed .linux base stop mid suffix final := by
  induction pre generalizing full final with
  | nil => exact ⟨full, rfl, run⟩
  | next live away fetched tail ih =>
    cases run with
    | returned stopped => exact (away stopped).elim
    | next _ _ another remaining =>
      rw [fetched] at another
      obtain rfl := Option.some.inj another
      obtain ⟨suffix, eq, last⟩ := ih remaining
      exact ⟨suffix, congrArg (_ :: ·) eq, last⟩

open Discv5.ShellNow.X86_64.Linux (ClockCompletion)

theorem clock_relabel_prefix {initialCompletion finalCompletion : ClockCompletion} {base sp stop : Val}
    {start mid : Cpu} {trace : List Discv5.ShellNow.X86_64.Linux.Observation}
    (pre : Discv5.ShellNow.X86_64.Linux.Replay initialCompletion base sp stop start trace mid)
    (beforeTrap : trace.any (fun obs => obs.call.isSome) = false) :
    Discv5.ShellNow.X86_64.Linux.Replay finalCompletion base sp stop start trace mid := by
  induction pre with
  | done => exact .done _
  | ordinary i insn live inside pc guard bytes decoded retired tail ih =>
    apply Discv5.ShellNow.X86_64.Linux.Replay.ordinary i insn live inside pc guard bytes decoded retired
    exact ih (by simpa [Discv5.ShellNow.X86_64.Linux.userEvent] using beforeTrap)
  | clock live inside pc bytes decoded number clockId buffer tail ih =>
    simp [Discv5.ShellNow.X86_64.Linux.clockEvent] at beforeTrap

/-- Clock prefixes that have not completed the native syscall can be
continued with the eventual clock result. After the syscall the result is
fixed by the native receipt. -/
theorem clock_prefix {initialCompletion finalCompletion : ClockCompletion} {base sp stop : Val}
    {start mid final : Cpu} {before full : List Discv5.ShellNow.X86_64.Linux.Observation}
    (prefixRun : Discv5.ShellNow.X86_64.Linux.Replay initialCompletion base sp stop start before mid)
    (run : Discv5.ShellNow.X86_64.Linux.Replay finalCompletion base sp stop start full final)
    (done : final.rip = stop)
    (matching : before.any (fun obs => obs.call.isSome) = true → initialCompletion = finalCompletion) :
    ∃ suffix, full = before ++ suffix ∧
      Discv5.ShellNow.X86_64.Linux.Replay finalCompletion base sp stop mid suffix final := by
  have prefixWithReceipt : Discv5.ShellNow.X86_64.Linux.Replay finalCompletion base sp stop start before mid := by
    cases beforeTrap : before.any (fun obs => obs.call.isSome)
    · exact clock_relabel_prefix prefixRun beforeTrap
    · exact matching beforeTrap ▸ prefixRun
  exact run.prefix done prefixWithReceipt


private def replayTrace {base stop : Val} {start finish : Cpu} {trace : List Observation}
    {effects : List Effect} (_ : Replay base stop originalSP start trace effects finish) : List Observation := trace

private def replayEffects {base stop : Val} {start finish : Cpu} {trace : List Observation}
    {effects : List Effect} (_ : Replay base stop originalSP start trace effects finish) : List Effect := effects

/-- A prefix that consumed the same native replies is an actual trace prefix,
including suspension inside either called symbol. -/
theorem Prefix.extend_trace {s mid final : Cpu} {before full : List Observation}
    {used actual rest : List Effect}
    (pre : Prefix s mid before used) (run : Finished s final full actual)
    (joined : actual = used ++ rest)
    (outsideClock : continuation s ≠ clockBase s.rip)
    (outsideEndpoint : continuation s ≠ endpointBase s.rip) :
    ∃ suffix, full = before ++ suffix := by
  cases pre with
  | caller step =>
    obtain ⟨suffix, eq, _⟩ := step.extend run.1 joined run.2
    exact ⟨suffix, eq⟩
  | endpoint startAt entry link stack child =>
    obtain ⟨after, eq, tail⟩ := startAt.extend run.1 joined run.2
    cases tail with
    | done => exact (outsideEndpoint (run.2.symm.trans entry)).elim
    | ordinary i _ _ _ pc => exact (ordinary_not_endpoint (pc.symm.trans entry)).elim
    | clock _ pc => exact (clock_not_endpoint (pc.symm.trans entry)).elim
    | endpoint _ _ _ _ finished later =>
      obtain ⟨left, childEq, _⟩ := endpoint_prefix child finished
      refine ⟨left.map .endpoint ++ replayTrace later, ?_⟩
      rw [eq, childEq, List.map_append]
      simp only [replayTrace, List.append_assoc]
    | poll _ _ _ pc =>
      exact (ordinary_not_endpoint (i := ⟨32, by decide⟩) (pc.symm.trans entry)).elim
    | recv _ _ _ pc =>
      exact (ordinary_not_endpoint (i := ⟨54, by decide⟩) (pc.symm.trans entry)).elim
  | @clock start _ _ _ childTrace completion startAt entry link stack child =>
    rw [List.append_assoc] at joined
    obtain ⟨after, eq, tail⟩ := startAt.extend run.1 joined run.2
    generalize effectEq : (if childTrace.any (fun obs => obs.call.isSome) then [.clock completion] else []) ++ rest = waiting at tail
    cases tail with
    | done => exact (outsideClock (run.2.symm.trans entry)).elim
    | ordinary i _ _ _ pc => exact (ordinary_not_clock (pc.symm.trans entry)).elim
    | clock eventual _ _ _ _ finished later =>
      have agree : ∀ marked : Bool, marked = true →
          (Effect.clock eventual :: replayEffects later) = (if marked then [.clock completion] else []) ++ rest →
          completion = eventual := by
        intro marked yes same
        simp only [yes, if_true, List.cons_append, List.nil_append, List.cons.injEq] at same
        exact (Effect.clock.inj same.1).symm
      have adjusted := finished.1
      rw [entry] at adjusted
      obtain ⟨left, childEq, _⟩ := clock_prefix child adjusted finished.2 (fun yes =>
        agree _ yes (by simpa only [replayEffects] using effectEq.symm))
      refine ⟨left.map .clock ++ replayTrace later, ?_⟩
      rw [eq, childEq, List.map_append]
      simp only [replayTrace, List.append_assoc]
    | endpoint pc => exact (clock_not_endpoint (entry.symm.trans pc)).elim
    | poll _ _ _ pc =>
      exact (ordinary_not_clock (i := ⟨32, by decide⟩) (pc.symm.trans entry)).elim
    | recv _ _ _ pc =>
      exact (ordinary_not_clock (i := ⟨54, by decide⟩) (pc.symm.trans entry)).elim

end Discv5.ShellReceive.X86_64.Linux
