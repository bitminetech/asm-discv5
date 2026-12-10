import Proofs.Discv5SessionPutARM64Calls
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem lift_find_length {base stop fb fs : Address} {s t : State} {trace : List Access}
    (run : Discv5.SessionFind.ARM64.Replay fb fs s trace t)
    (outside : ∀ e ∈ trace, e.pc ≠ stop) :
    ∃ events, Replay base stop s events t ∧ events.length = trace.length := by
  induction run with
  | done => exact ⟨[], .done _, rfl⟩
  | @next s t i trace running inside fetched rest ih =>
    have ne : s.pc ≠ stop := by
      have h := outside (Discv5.SessionFind.ARM64.observe s i) (by simp)
      simpa only [find_observe_pc] using h
    have tail : ∀ e ∈ trace, e.pc ≠ stop := by
      intro e he
      exact outside e (by simp [he])
    obtain ⟨events, replay, len⟩ := ih tail
    have fetch : (program base).fetchMem s.mem s.pc = some i := by
      simpa [program, Discv5.SessionFind.ARM64.program, Program.fetchMem, Program.externAt?, Program.ofWords] using fetched
    have eval : (program base).evalInst i s = (Discv5.SessionFind.ARM64.program fb).evalInst i s := by
      rfl
    exact ⟨observe s i :: events, .next running ne fetch (by simpa only [eval] using replay), by simpa using len⟩


theorem lift_copy_length {base stop cb cs : Address} {s t : State} {trace : List Discv5.Copy.ARM64.Observation}
    (run : Discv5.Copy.ARM64.Replay cb cs s trace t)
    (outside : ∀ e ∈ trace, e.pc ≠ stop)
    (allowed : ∀ e ∈ trace, e.instruction ∈ Discv5.Copy.ARM64.instructions) :
    ∃ events, Replay base stop s events t ∧ events.length = trace.length := by
  induction run with
  | done => exact ⟨[], .done _, rfl⟩
  | @next s t i trace running inside fetched rest ih =>
    have ne : s.pc ≠ stop := by
      have h := outside (Discv5.Copy.ARM64.observe s i) (by simp)
      simpa only [copy_observe_pc] using h
    have tail : ∀ e ∈ trace, e.pc ≠ stop := by
      intro e he
      exact outside e (by simp [he])
    have tailAllowed : ∀ e ∈ trace, e.instruction ∈ Discv5.Copy.ARM64.instructions := by
      intro e he
      exact allowed e (by simp [he])
    obtain ⟨events, replay, len⟩ := ih tail tailAllowed
    have fetch : (program base).fetchMem s.mem s.pc = some i := by
      simpa [program, Discv5.Copy.ARM64.program, Program.fetchMem, Program.externAt?, Program.ofWords] using fetched
    have inst := allowed (Discv5.Copy.ARM64.observe s i) (by simp)
    have instEq : (Discv5.Copy.ARM64.observe s i).instruction = i := by
      unfold Discv5.Copy.ARM64.observe
      repeat split <;> rfl
    rw [instEq] at inst
    have eval : (program base).evalInst i s = (Discv5.Copy.ARM64.program cb).evalInst i s := by
      simp only [Discv5.Copy.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at inst
      rcases inst with h|h|h|h|h|h|h|h|h|h|h|h <;> subst i <;> rfl
    exact ⟨observe s i :: events, .next running ne fetch (by simpa only [eval] using replay), by simpa using len⟩


end Discv5.SessionPut.ARM64
