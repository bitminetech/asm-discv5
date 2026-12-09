import Proofs.Discv5CandidateInsertX86_64CloserLift
import Equal.Discv5CloserX86_64

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 4096

theorem checkedCloser {a : Authority} {initial s : Cpu} {index : Nat} (entry : Entry a initial)
    (inside : index < count initial) (ready : CloserCall initial s index) :
    let entered := enteredCloser initial s
    ∃ t events,
      Discv5.Requirements.Closer.X86_64.Completed entered t events ∧
      NativeTrace initial.rip (continuation initial) entered (events.map (closerAccess (closerPC initial.rip))) t ∧
      t.regs.rax = Discv5.Requirements.Closer.X86_64.referenceResult entered ∧
      t.rip = closerResume initial.rip ∧ t.regs.rsp = spillAddress initial 7 ∧
      Discv5.Model.Closer.X86_64.Preserves entered t ∧ t.ms = none ∧ events.length ≤ 51 := by
  let entered := enteredCloser initial s
  have checked := checkedCloserEntry entry inside ready
  let callee := X86_64.discv5_closer.equal
  obtain ⟨⟨t, events, complete, bound⟩, _⟩ := callee.termination (closerAuthority a) entered checked
  have output := callee.reference (closerAuthority a) entered t events checked complete
  obtain ⟨returned, preserved, popped⟩ := callee.abi (closerAuthority a) entered t events checked complete
  have running := (callee.memorySafety (closerAuthority a) entered checked).1 t events complete.1 |>.2
  obtain ⟨_, _, spEq, link⟩ := enter_closer entry ready
  have atResume : t.rip = closerResume initial.rip := by
    change t.rip = entered.mem.readSize .q entered.regs.rsp at returned
    rwa [spEq, link] at returned
  have stack : t.regs.rsp = spillAddress initial 7 := by
    change t.regs.rsp = entered.regs.rsp + 8#64 at popped
    rw [popped, spEq, ← Discv5.Bucket.X86_64.spill_one_less]
    exact BitVec.sub_add_cancel _ _
  exact ⟨t, events, complete, inlineCloser entry complete.1, output, atResume, stack, preserved, running, bound⟩

end Discv5.CandidateInsert.X86_64
