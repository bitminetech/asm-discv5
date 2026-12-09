import Proofs.Discv5CandidateInsertX86_64FindSetup

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress spill_one_less call_effect read_write_word)
set_option maxRecDepth 4096

def findResume (base : Address) : Address := sitePC base 20
def enteredFind (initial before : Cpu) : Cpu :=
  (before.push .q (findResume initial.rip)).setRip (findPC initial.rip)

theorem insert_find_target (base : Address) : sitePC base 19 + 5#64 + (-224#64) = findPC base := by
  change base + 59#64 + 5#64 + (-224#64) = base - 160#64
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem find_resume (base : Address) : sitePC base 19 + 5#64 = findResume base := by
  change base + 59#64 + 5#64 = base + 64#64
  bv_decide

theorem enter_find {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (ready : FindCall initial s) :
    Replay initial.rip (continuation initial) s
      [⟨sitePC initial.rip 19, 5, none, some (spillAddress initial 8, 8)⟩]
      (enteredFind initial s) ∧
    StackFrame initial (enteredFind initial s).mem ∧
    (enteredFind initial s).regs.rsp = spillAddress initial 8 ∧
    (enteredFind initial s).mem.readSize .q (spillAddress initial 8) = findResume initial.rip := by
  have region : (⟨findPC initial.rip, Discv5.CandidateFind.Image.x86_64Bytes.length⟩ : Region) ∈ code initial.rip := by simp [code]
  have valid := entry.codeValid _ region
  have atStart := offset_in valid (i := 0) (by decide : 0 < Discv5.CandidateFind.Image.x86_64Bytes.length)
  have canonicalTarget : canonical (findPC initial.rip) = true := by
    simpa using (entry.executable _ region _ atStart).2
  have effect : step (instructionAt 19) s = enteredFind initial s := by
    change step ⟨.call (.rel (-224#64)), 5⟩ s = _
    rw [call_effect s _ ready.cursor.live (by rw [ready.cursor.pc, insert_find_target]; exact canonicalTarget),
      ready.cursor.pc, insert_find_target, find_resume]
    rfl
  have obs : observe s (instructionAt 19) =
      ⟨sitePC initial.rip 19, 5, none, some (spillAddress initial 8, 8)⟩ := by
    change (⟨s.rip, 5, none, some (s.regs.rsp - 8#64, 8)⟩ : Access) = _
    rw [ready.cursor.pc, ready.stackPtr, spill_one_less]
  have replay := ready.cursor.instruction entry effect obs
  have stack : (enteredFind initial s).regs.rsp = spillAddress initial 8 := by
    change s.regs.rsp - 8#64 = _
    rw [ready.stackPtr, spill_one_less]
  have memory : (enteredFind initial s).mem = s.mem.writeSize .q (spillAddress initial 8) (findResume initial.rip) := by
    change s.mem.writeSize .q (s.regs.rsp - 8#64) _ = _
    rw [ready.stackPtr, spill_one_less]
  refine ⟨replay, memory.symm ▸ ready.cursor.frame.call entry _, stack, ?_⟩
  rw [memory, read_write_word]

end Discv5.CandidateInsert.X86_64
