import Proofs.Discv5CandidateInsertX86_64CopyEntry

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress spill_one_less)
set_option maxRecDepth 4096

theorem copyConcrete {g : Discv5.Copy.X86_64.Grants} {s : Cpu} (entry : Discv5.Copy.X86_64.Entry g s) :
    Discv5.Copy.X86_64.Completed s (Discv5.Copy.X86_64.afterCall s)
      (Discv5.Copy.X86_64.callTrace s.rip s.regs.rdi s.regs.rsi s.regs.rsp s.regs.rdx.toNat) := by
  have sites : ∀ offset ∈ Discv5.Copy.X86_64.offsets, offset < Discv5.Copy.Image.x86_64.length := by decide +kernel
  refine ⟨Discv5.Copy.X86_64.replay s entry.live entry.dfClear entry.loaded entry.canonicalReturn ?_ ?_ ?_ ?_, rfl⟩
  · intro offset member equal
    change Discv5.Copy.X86_64.continuation s = (Discv5.Copy.X86_64.code s).base + BitVec.ofNat 64 offset at equal
    exact entry.externalReturn (equal ▸ offset_in entry.codeValid (sites offset member))
  · intro i hi j hj equal
    exact entry.separateCode _ (offset_in entry.codeValid hj)
      (equal.symm ▸ offset_in entry.destinationValid hi)
  · intro i hi j hj equal
    exact entry.separateStack _ (offset_in entry.stackValid hj)
      (equal.symm ▸ offset_in entry.destinationValid hi)
  · intro i hi j hj equal
    exact entry.separate _ (offset_in entry.sourceValid hj)
      (equal.symm ▸ offset_in entry.destinationValid hi)

theorem checkedCopy {a : Authority} {initial s : Cpu} {site next : Site} {src dst : Address} {width : Nat}
    (entry : Entry a initial) (args : CopyArgs a initial s site next src dst width) (disp : Address)
    (op : instructionAt site = ⟨.call (.rel disp), 5⟩)
    (target : sitePC initial.rip site + 5#64 + disp = copyPC initial.rip)
    (resume : sitePC initial.rip site + 5#64 = copyResume initial next) :
    let entered := enteredCopy initial s next
    ∃ t events,
      Discv5.Copy.X86_64.Completed entered t events ∧
      NativeTrace initial.rip (continuation initial) entered (events.map copyAccess) t ∧
      t = Discv5.Copy.X86_64.afterCall entered ∧
      t.rip = copyResume initial next ∧ t.regs.rsp = spillAddress initial 7 ∧
      t.ms = none ∧ events.length = width + 4 := by
  let entered := enteredCopy initial s next
  have checked := checkedCopyEntry entry args disp op target resume
  let callee := X86_64.discv5_copy.equal
  obtain ⟨⟨t, events, complete, live, length⟩, _⟩ := callee.termination (copyGrants a) entered checked
  have exactState := (complete.1.unique (copyConcrete checked).1 complete.2 (copyConcrete checked).2).1
  obtain ⟨_, _, sp, link⟩ := enter_copy entry args disp op target resume
  have atResume : t.rip = copyResume initial next := by
    have returned := complete.2
    change t.rip = entered.mem.readSize .q entered.regs.rsp at returned
    rwa [sp, link] at returned
  have stack : t.regs.rsp = spillAddress initial 7 := by
    have abi := callee.abi (copyGrants a) entered t events checked complete
    rw [abi.2.1, sp, ← spill_one_less]
    exact BitVec.sub_add_cancel _ _
  have len : events.length = width + 4 := by
    rw [length]
    change s.regs.rdx.toNat + 4 = _
    rw [args.length, BitVec.toNat_ofNat, Nat.mod_eq_of_lt args.lengthBound]
  exact ⟨t, events, complete, inlineCopy entry complete.1, exactState, atResume, stack, live, len⟩

end Discv5.CandidateInsert.X86_64
