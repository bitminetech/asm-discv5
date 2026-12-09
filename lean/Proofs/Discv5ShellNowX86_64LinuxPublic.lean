import Proofs.Discv5ShellNowX86_64LinuxFrame

namespace Discv5.ShellNow.X86_64.Linux

open X86 Discv5.Baseline

theorem public_result {s t : Cpu} {a b : ClockCompletion} (same : PublicEq s t a b) :
    Discv5.ShellNow.reference a.reply = Discv5.ShellNow.reference b.reply := by
  cases a with
  | sample x sx =>
    cases b with
    | sample y sy =>
      have pair := same.operands
      simp only [publicOperands, ClockCompletion.reply, Option.some.injEq, Prod.mk.injEq] at pair
      simp [ClockCompletion.reply, Discv5.ShellNow.reference, pair.1, pair.2]
    | error n p bound writes saved =>
      have pair := same.operands
      simp [publicOperands, ClockCompletion.reply] at pair
  | error n p bound writes saved =>
    cases b with
    | sample y sy =>
      have pair := same.operands
      simp [publicOperands, ClockCompletion.reply] at pair
    | error m q limit other scratch => rfl

theorem disclosure_proof : requirements.disclosure := by
  intro left right c d a b af bf ta tb ea eb pub ca cb
  rw [reference_proof left c a af ta ea ca, reference_proof right d b bf tb eb cb]
  exact public_result pub

theorem trace_calls {g : Grants} {s : Cpu} (entry : Entry g s) (c : ClockCompletion) :
    (programTrace c s).filterMap Observation.call = [⟨228, 1, (timespec s.regs.rsp).base⟩] := by
  have arguments := ready_arguments s entry.live
  cases c <;> simp [programTrace, successTrace, errorTrace, userEvent, clockEvent, arguments]

end Discv5.ShellNow.X86_64.Linux
