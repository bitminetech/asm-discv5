import Proofs.Discv5CandidateInsertX86_64Prepare

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress spill_one_less call_effect read_write_word)
set_option maxRecDepth 4096

def equalResume (base : Address) : Address := sitePC base 15
def enteredEqual (initial before : Cpu) : Cpu :=
  (before.push .q (equalResume initial.rip)).setRip (equalPC initial.rip)

theorem equal_target (base : Address) : sitePC base 14 + 5#64 + (-11276#64) = equalPC base := by
  change base + 39#64 + 5#64 + (-11276#64) = base - 11232#64
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem equal_resume (base : Address) : sitePC base 14 + 5#64 = equalResume base := by
  change base + 39#64 + 5#64 = base + 44#64
  bv_decide

theorem enter_equal {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (ready : EqualCall initial s) :
    Replay initial.rip (continuation initial) s
      [⟨sitePC initial.rip 14, 5, none, some (spillAddress initial 8, 8)⟩]
      (enteredEqual initial s) ∧
    StackFrame initial (enteredEqual initial s).mem ∧
    (enteredEqual initial s).regs.rsp = spillAddress initial 8 ∧
    (enteredEqual initial s).mem.readSize .q (spillAddress initial 8) = equalResume initial.rip := by
  have region : (⟨equalPC initial.rip, Discv5.Model.ByteEqual.Image.x86_64Bytes.length⟩ : Region) ∈ code initial.rip := by simp [code]
  have valid := entry.codeValid _ region
  have atStart := offset_in valid (i := 0) (by decide : 0 < Discv5.Model.ByteEqual.Image.x86_64Bytes.length)
  have canonicalTarget : canonical (equalPC initial.rip) = true := by
    simpa using (entry.executable _ region _ atStart).2
  have effect : step (instructionAt 14) s = enteredEqual initial s := by
    change step ⟨.call (.rel (-11276#64)), 5⟩ s = _
    rw [call_effect s _ ready.cursor.live (by rw [ready.cursor.pc, equal_target]; exact canonicalTarget),
      ready.cursor.pc, equal_target, equal_resume]
    rfl
  have obs : observe s (instructionAt 14) =
      ⟨sitePC initial.rip 14, 5, none, some (spillAddress initial 8, 8)⟩ := by
    change (⟨s.rip, 5, none, some (s.regs.rsp - 8#64, 8)⟩ : Access) = _
    rw [ready.cursor.pc, ready.stackPtr, spill_one_less]
  have replay := ready.cursor.instruction entry effect obs
  have stack : (enteredEqual initial s).regs.rsp = spillAddress initial 8 := by
    change s.regs.rsp - 8#64 = _
    rw [ready.stackPtr, spill_one_less]
  have memory : (enteredEqual initial s).mem = s.mem.writeSize .q (spillAddress initial 8) (equalResume initial.rip) := by
    change s.mem.writeSize .q (s.regs.rsp - 8#64) _ = _
    rw [ready.stackPtr, spill_one_less]
  refine ⟨replay, memory.symm ▸ ready.cursor.frame.call entry _, stack, ?_⟩
  rw [memory, read_write_word]

end Discv5.CandidateInsert.X86_64
