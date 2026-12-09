import Proofs.Discv5CandidateInsertX86_64FindFetch
import Equal.Discv5CandidateFindX86_64

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000


/-- Apply the separately checked candidate-find theorem to the concrete nested call. -/
theorem checkedFind {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (ready : FindCall initial s) :
    let entered := enteredFind initial s
    ∃ t trace,
      Discv5.CandidateFind.X86_64.Completed entered t trace ∧
      NativeTrace initial.rip (continuation initial) entered trace t ∧
      Discv5.CandidateFind.X86_64.Returned entered t ∧
      t.rip = findResume initial.rip ∧ t.regs.rsp = spillAddress initial 7 ∧ t.ms = none ∧
      Discv5.Requirements.ByteEqual.X86_64.SavedRegisters entered t ∧
      Discv5.CandidateFind.X86_64.Frame entered t.mem ∧
      Discv5.CandidateFind.X86_64.ambient t = Discv5.CandidateFind.X86_64.ambient entered ∧
      trace.length ≤ Discv5.CandidateFind.X86_64.bound := by
  let entered := enteredFind initial s
  have checked := checkedFindEntry entry ready
  let callee := X86_64.discv5_candidate_find.equal
  obtain ⟨⟨t, trace, complete, bound⟩, _⟩ := callee.termination a entered checked
  have output := callee.reference a entered t trace checked complete
  obtain ⟨returned, popped, running, saved⟩ := callee.abi a entered t trace checked complete
  have frame := (callee.memorySafety a entered t trace checked complete).2
  have ambient := (callee.effects a entered t trace checked complete).2
  obtain ⟨_, _, spEq, link⟩ := enter_find entry ready
  have atResume : t.rip = findResume initial.rip := by
    change t.rip = entered.mem.readSize .q entered.regs.rsp at returned
    rwa [spEq, link] at returned
  have stack : t.regs.rsp = spillAddress initial 7 := by
    change t.regs.rsp = entered.regs.rsp + 8#64 at popped
    rw [popped, spEq, ← Discv5.Bucket.X86_64.spill_one_less]
    exact BitVec.sub_add_cancel _ _
  exact ⟨t, trace, complete, inlineFindOuter entry complete.1, output, atResume, stack, running, saved, frame, ambient, bound⟩

end Discv5.CandidateInsert.X86_64
