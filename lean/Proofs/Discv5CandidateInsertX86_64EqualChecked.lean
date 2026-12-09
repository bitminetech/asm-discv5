import Proofs.Discv5CandidateInsertX86_64EqualEntry
import Equal.Discv5ByteEqualX86_64

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 4096

/-- The separately checked equality theorem supplies the callee result, ABI,
and stable machine state for the concrete nested call. -/
theorem checkedEqual {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (ready : EqualCall initial s) :
    let entered := enteredEqual initial s
    ∃ t sites,
      Discv5.Requirements.ByteEqual.X86_64.Completed entered t sites ∧
      NativeTrace initial.rip (continuation initial) entered
        (blend (equalPC initial.rip) sites (Discv5.Model.ByteEqual.X86_64.dataReads entered sites)) t ∧
      t.regs.rax = Discv5.Requirements.ByteEqual.X86_64.referenceResult entered ∧
      t.rip = equalResume initial.rip ∧ t.regs.rsp = spillAddress initial 7 ∧
      Discv5.Requirements.ByteEqual.X86_64.SavedRegisters entered t ∧
      Discv5.Requirements.ByteEqual.X86_64.StableMachineState entered t := by
  let entered := enteredEqual initial s
  have checked := checkedEqualEntry entry ready
  let callee := X86_64.discv5_equal.equal
  obtain ⟨⟨t, sites, complete, _⟩, _⟩ := callee.termination a.toAuthority entered checked
  have output := callee.reference a.toAuthority entered t sites checked complete
  obtain ⟨returned, popped, saved, stable⟩ := callee.abi a.toAuthority entered t sites checked complete
  obtain ⟨_, _, spEq, link⟩ := enter_equal entry ready
  have atResume : t.rip = equalResume initial.rip := by
    change t.rip = entered.mem.readSize .q entered.regs.rsp at returned
    rwa [spEq, link] at returned
  have stack : t.regs.rsp = spillAddress initial 7 := by
    change t.regs.rsp = entered.regs.rsp + 8#64 at popped
    rw [popped, spEq, ← Discv5.Bucket.X86_64.spill_one_less]
    exact BitVec.sub_add_cancel _ _
  exact ⟨t, sites, complete, inlineEqual entry complete.1, output, atResume, stack, saved, stable⟩

end Discv5.CandidateInsert.X86_64
