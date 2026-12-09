import Proofs.Discv5CandidateInsertX86_64CloserSetup

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress spill_one_less call_effect read_write_word)
set_option maxRecDepth 4096

def closerResume (base : Address) : Address := sitePC base 31
def enteredCloser (initial before : Cpu) : Cpu :=
  (before.push .q (closerResume initial.rip)).setRip (closerPC initial.rip)

theorem insert_closer_target (base : Address) : sitePC base 30 + 5#64 + (-169#64) = closerPC base := by
  change base + 100#64 + 5#64 + (-169#64) = base - 64#64
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem closer_resume (base : Address) : sitePC base 30 + 5#64 = closerResume base := by
  change base + 100#64 + 5#64 = base + 105#64
  bv_decide

theorem enter_closer {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    {index : Nat} (ready : CloserCall initial s index) :
    Replay initial.rip (continuation initial) s
      [⟨sitePC initial.rip 30, 5, none, some (spillAddress initial 8, 8)⟩]
      (enteredCloser initial s) ∧
    StackFrame initial (enteredCloser initial s).mem ∧
    (enteredCloser initial s).regs.rsp = spillAddress initial 8 ∧
    (enteredCloser initial s).mem.readSize .q (spillAddress initial 8) = closerResume initial.rip := by
  have region : (⟨closerPC initial.rip, Discv5.Model.Closer.Image.x86_64Bytes.length⟩ : Region) ∈ code initial.rip := by simp [code]
  have valid := entry.codeValid _ region
  have atStart := offset_in valid (i := 0) (by decide : 0 < Discv5.Model.Closer.Image.x86_64Bytes.length)
  have canonicalTarget : canonical (closerPC initial.rip) = true := by
    simpa using (entry.executable _ region _ atStart).2
  have effect : step (instructionAt 30) s = enteredCloser initial s := by
    change step ⟨.call (.rel (-169#64)), 5⟩ s = _
    rw [call_effect s _ ready.cursor.live (by rw [ready.cursor.pc, insert_closer_target]; exact canonicalTarget),
      ready.cursor.pc, insert_closer_target, closer_resume]
    rfl
  have obs : observe s (instructionAt 30) =
      ⟨sitePC initial.rip 30, 5, none, some (spillAddress initial 8, 8)⟩ := by
    change (⟨s.rip, 5, none, some (s.regs.rsp - 8#64, 8)⟩ : Access) = _
    rw [ready.cursor.pc, ready.stackPtr, spill_one_less]
  have replay := ready.cursor.instruction entry effect obs
  have stack : (enteredCloser initial s).regs.rsp = spillAddress initial 8 := by
    change s.regs.rsp - 8#64 = _
    rw [ready.stackPtr, spill_one_less]
  have memory : (enteredCloser initial s).mem = s.mem.writeSize .q (spillAddress initial 8) (closerResume initial.rip) := by
    change s.mem.writeSize .q (s.regs.rsp - 8#64) _ = _
    rw [ready.stackPtr, spill_one_less]
  refine ⟨replay, memory.symm ▸ ready.cursor.frame.call entry _, stack, ?_⟩
  rw [memory, read_write_word]

end Discv5.CandidateInsert.X86_64
