import Proofs.Discv5SessionPutX86_64CopyTrace
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def copiesTrace (base : Address) (s : Cpu) (first second : List Discv5.Copy.X86_64.Observation) : List Access :=
  (((firstCopySetupTrace base ++ [⟨sitePC base (32 : Site), 5, none, some (s.regs.rsp - 8#64, 8)⟩]) ++ first.map copyObservation) ++
   ((secondCopySetupTrace base ++ [⟨sitePC base (36 : Site), 5, none, some (s.regs.rsp - 8#64, 8)⟩]) ++ second.map copyObservation))

theorem copies_window_pc {g1 g2 : Discv5.Copy.X86_64.Grants} {base high low : Address}
    {s a t : Cpu} {first second : List Discv5.Copy.X86_64.Observation}
    (firstEntry : Discv5.Copy.X86_64.Entry g1 (firstCopyInput base s))
    (secondEntry : Discv5.Copy.X86_64.Entry g2 (secondCopyInput base a))
    (firstDone : Discv5.Copy.X86_64.Completed (firstCopyInput base s) a first)
    (secondDone : Discv5.Copy.X86_64.Completed (secondCopyInput base a) t second)
    (stack : s.regs.rsp = high) (nextStack : a.regs.rsp = high)
    (below : high - 8#64 = low) (apart : high ≠ low) :
    (∀ e ∈ copiesTrace base s first second, StackWindowEvent high low e) ∧
    (∀ e ∈ copiesTrace base s first second, ParentSafePC base e) := by
  have oneStack : (firstCopyInput base s).regs.rsp = low := by
    simpa [firstCopyInput, firstCopyReady, Regs.set, stack] using below
  have twoStack : (secondCopyInput base a).regs.rsp = low := by
    simpa [secondCopyInput, secondCopyReady, Regs.set, nextStack] using below
  have onePC : (firstCopyInput base s).rip = copyTarget base := by simp [firstCopyInput]
  have twoPC : (secondCopyInput base a).rip = copyTarget base := by simp [secondCopyInput]
  have calls : s.regs.rsp - 8#64 = low := by rw [stack]; exact below
  constructor <;> intro e member
  all_goals simp only [copiesTrace, List.mem_append] at member
  all_goals rcases member with (firstSetup | firstChild) | (secondSetup | secondChild)
  · simp only [firstCopySetupTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at firstSetup
    rcases firstSetup with (rfl | rfl | rfl) | rfl <;> simp [StackWindowEvent, calls]
  · exact copy_trace_window firstEntry firstDone oneStack apart e firstChild
  · simp only [secondCopySetupTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at secondSetup
    rcases secondSetup with (rfl | rfl | rfl) | rfl <;> simp [StackWindowEvent, calls]
  · exact copy_trace_window secondEntry secondDone twoStack apart e secondChild
  · simp only [firstCopySetupTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at firstSetup
    rcases firstSetup with (rfl | rfl | rfl) | rfl <;> simpa [ParentSafePC] using parent_safe_site base _ (by decide) (by decide)
  · exact copy_trace_pc firstEntry firstDone onePC e firstChild
  · simp only [secondCopySetupTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at secondSetup
    rcases secondSetup with (rfl | rfl | rfl) | rfl <;> simpa [ParentSafePC] using parent_safe_site base _ (by decide) (by decide)
  · exact copy_trace_pc secondEntry secondDone twoPC e secondChild
end Discv5.SessionPut.X86_64
