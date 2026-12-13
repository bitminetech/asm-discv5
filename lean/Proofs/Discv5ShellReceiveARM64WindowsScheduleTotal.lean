import Proofs.Discv5ShellReceiveARM64WindowsSchedule

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary WindowsWait
open Discv5.ShellNow.ARM64.System (Completion)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def Effect.site {socket : Socket} (api : APIs) (base : Address) : Effect socket → Address
  | .clock _ => clockPC base
  | .poll .. => api.poll
  | .receive .. => api.receive
  | .lastError .. => api.error

def Effect.BeforeError {socket : Socket} : Effect socket → Option UInt32 → Prop
  | .clock _, _ => True
  | .poll .., pending | .receive .., pending => pending = none
  | .lastError e _, pending => pending = some e

theorem Replay.cutEffect {api owner socket s out old final trace effects pre next rest}
    (run : Replay api owner socket s old trace effects out final)
    (atSplit : effects = pre ++ next :: rest) :
    ∃ mid before pending, Replay api owner socket s old before pre mid pending ∧
      mid.pc = next.site api owner.pc ∧ next.BeforeError pending := by
  induction run generalizing pre with
  | done => cases pre <;> simp at atSplit
  | instruction instr live inside atPC fetch encoded loan tail ih =>
    obtain ⟨mid, _, pending, front, atHead, beforeError⟩ := ih atSplit
    exact ⟨mid, _, pending, .instruction instr live inside atPC fetch encoded loan front, atHead, beforeError⟩
  | endpoint atPC link checked source target run tail ih =>
    obtain ⟨mid, _, pending, front, atHead, beforeError⟩ := ih atSplit
    exact ⟨mid, _, pending, .endpoint atPC link checked source target run front, atHead, beforeError⟩
  | clock c atPC link stack checked run tail ih =>
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at atSplit
      obtain ⟨rfl, _⟩ := atSplit
      exact ⟨_, [], _, .done _ _, atPC, trivial⟩
    | cons head more =>
      simp only [List.cons_append, List.cons.injEq] at atSplit
      obtain ⟨rfl, rest⟩ := atSplit
      obtain ⟨mid, _, pending, front, atHead, beforeError⟩ := ih rest
      exact ⟨mid, _, pending, .clock c atPC link stack checked run front, atHead, beforeError⟩
  | poll regs c live atPC link frame args loan tail ih =>
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at atSplit
      obtain ⟨rfl, _⟩ := atSplit
      exact ⟨_, [], _, .done _ _, atPC, rfl⟩
    | cons head more =>
      simp only [List.cons_append, List.cons.injEq] at atSplit
      obtain ⟨rfl, rest⟩ := atSplit
      obtain ⟨mid, _, pending, front, atHead, beforeError⟩ := ih rest
      exact ⟨mid, _, pending, .poll regs c live atPC link frame args loan front, atHead, beforeError⟩
  | receive regs c live atPC link frame args loan sender tail ih =>
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at atSplit
      obtain ⟨rfl, _⟩ := atSplit
      exact ⟨_, [], _, .done _ _, atPC, rfl⟩
    | cons head more =>
      simp only [List.cons_append, List.cons.injEq] at atSplit
      obtain ⟨rfl, rest⟩ := atSplit
      obtain ⟨mid, _, pending, front, atHead, beforeError⟩ := ih rest
      exact ⟨mid, _, pending, .receive regs c live atPC link frame args loan sender front, atHead, beforeError⟩
  | lastError regs e valid live atPC link frame tail ih =>
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at atSplit
      obtain ⟨rfl, _⟩ := atSplit
      exact ⟨_, [], _, .done _ _, atPC, rfl⟩
    | cons head more =>
      simp only [List.cons_append, List.cons.injEq] at atSplit
      obtain ⟨rfl, rest⟩ := atSplit
      obtain ⟨mid, _, pending, front, atHead, beforeError⟩ := ih rest
      exact ⟨mid, _, pending, .lastError regs e valid live atPC link frame front, atHead, beforeError⟩

end Discv5.ShellReceive.ARM64.Windows
