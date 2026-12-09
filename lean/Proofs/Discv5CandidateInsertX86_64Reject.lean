import Proofs.Discv5CandidateInsertX86_64EqualBranch
import Proofs.Discv5CandidateInsertX86_64Finish
import Proofs.Discv5CandidateInsertX86_64Native

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 4096

def rejectTrace (s : Cpu) : List Access := [event s.rip 64] ++ finishTrace s

theorem reject {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (start : EqualBranched initial s true) :
    ∃ t, NativeTrace initial.rip (continuation initial) s (rejectTrace initial) t ∧
      ABIFrame initial t ∧ Frame initial t.mem ∧ ambient t = ambient initial ∧ t.regs.rax = 0 := by
  let u := retire 64 s
  have effect := zeroResult s start.cursor.live
  have dst : s.rip + 2#64 = sitePC initial.rip 65 := start.cursor.pc ▸ site_add _ 64 65 2 (by decide)
  have obs : observe s (instructionAt 64) = event initial.rip 64 := by
    change (⟨s.rip, 2, none, none⟩ : Access) = _
    exact congrArg (fun p => (⟨p, 2, none, none⟩ : Access)) start.cursor.pc
  have first := effect.atSite entry start.cursor rfl dst obs
  have sp : u.regs.rsp = Discv5.Bucket.X86_64.spillAddress initial 7 := effect.regs.symm ▸ start.stackPtr
  obtain ⟨t, rest, abi, memory, stable, result⟩ := finish entry first.2 sp
  refine ⟨t, NativeTrace.ofReplay (first.1.append rest), abi, memory, stable, ?_⟩
  rw [result, effect.regs]

theorem localRejected {a : Authority} {initial : Cpu} (entry : Entry a initial)
    (same : identifier initial.mem (localId initial) = identifier initial.mem (node initial)) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) initial trace t ∧
      ABIFrame initial t ∧ Frame initial t.mem ∧ ambient t = ambient initial ∧ t.regs.rax = 0 := by
  obtain ⟨p, prep, args⟩ := prepare entry
  obtain ⟨c, setup, ready⟩ := equalSetup entry args
  obtain ⟨call, _, _, _⟩ := enter_equal entry ready
  obtain ⟨e, _, callee, post, _, _⟩ := equalPost entry ready
  obtain ⟨b, branch, split⟩ := equalBranch entry post
  have matched : EqualBranched initial b true := by simpa [same] using split
  obtain ⟨t, tail, abi, memory, stable, result⟩ := reject entry matched
  exact ⟨t, _, (((NativeTrace.ofReplay (prep.append setup)).append
      (NativeTrace.ofReplay call)).append callee).append ((NativeTrace.ofReplay branch).append tail),
    abi, memory, stable, result⟩

end Discv5.CandidateInsert.X86_64
