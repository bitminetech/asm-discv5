import Proofs.Discv5CandidateInsertX86_64FindBranch
import Proofs.Discv5CandidateInsertX86_64Reject

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline

theorem findRejected {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (start : FindBranched initial s true) :
    ∃ t, NativeTrace initial.rip (continuation initial) s (rejectTrace initial) t ∧
      ABIFrame initial t ∧ Frame initial t.mem ∧ ambient t = ambient initial ∧ t.regs.rax = 0 := by
  exact reject entry ⟨start.cursor, start.stackPtr, start.scratchReg, start.lookupReg, start.nodeReg⟩

theorem duplicateRejected {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (ready : FindCall initial s)
    (present : Discv5.Reference.CandidateFind.result
      (Discv5.CandidateFind.X86_64.lookup (enteredFind initial s))
      (Discv5.CandidateFind.X86_64.request (enteredFind initial s))
      (Discv5.CandidateFind.X86_64.slotData (enteredFind initial s))
      (Discv5.CandidateFind.X86_64.count (enteredFind initial s)) ≠ 0#64) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) s trace t ∧
      ABIFrame initial t ∧ Frame initial t.mem ∧ ambient t = ambient initial ∧ t.regs.rax = 0 := by
  obtain ⟨call, _, _, _⟩ := enter_find entry ready
  obtain ⟨u, calleeTrace, callee, post, _, _⟩ := findPost entry ready
  have nonzero : u.regs.rax ≠ 0#64 := by
    rw [post.value]
    exact present
  obtain ⟨v, branch, split⟩ := findBranch entry post
  have flag : (u.regs.rax != 0#64) = true := by
    simp only [bne_iff_ne]
    exact nonzero
  have matched : FindBranched initial v true := by rw [← flag]; exact split
  obtain ⟨t, tail, abi, memory, stable, result⟩ := findRejected entry matched
  exact ⟨t, _, ((NativeTrace.ofReplay call).append callee).append ((NativeTrace.ofReplay branch).append tail),
    abi, memory, stable, result⟩

end Discv5.CandidateInsert.X86_64
