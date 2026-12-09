import Proofs.Discv5CandidateInsertX86_64FindChecked

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress read_word_unchanged)
set_option maxRecDepth 4096

theorem find_saved_outside {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (ready : FindCall initial s) {i j : Nat} (hi : i < 6) (hj : j < 8) :
    ¬(Discv5.CandidateFind.X86_64.stack (enteredFind initial s)).Contains
      (spillAddress initial (i + 1) + BitVec.ofNat 64 j) := by
  intro inside
  have sp := (enter_find entry ready).2.2.1
  have spNat : (spillAddress initial 8).toNat = initial.regs.rsp.toNat - 64 := by
    simpa using slot_nat entry (by decide : 8 ≤ 8)
  have savedNat : (spillAddress initial (i + 1)).toNat = initial.regs.rsp.toNat - 8 * (i + 1) :=
    slot_nat entry (by omega)
  have bound := initial.regs.rsp.isLt
  have enough := entry.stackLower
  have byteNat : (spillAddress initial (i + 1) + BitVec.ofNat 64 j).toNat =
      initial.regs.rsp.toNat - 8 * (i + 1) + j := by
    rw [BitVec.toNat_add, savedNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  change ((enteredFind initial s).regs.rsp - 64#64).toNat ≤ _ ∧
    _ < ((enteredFind initial s).regs.rsp - 64#64).toNat + 64 at inside
  rw [sp, BitVec.toNat_sub_of_le (by change 64 ≤ (spillAddress initial 8).toNat; omega), spNat, byteNat] at inside
  simp only [BitVec.toNat_ofNat] at inside
  omega

theorem StackFrame.afterFind {a : Authority} {initial s t : Cpu} (entry : Entry a initial)
    (ready : FindCall initial s) (frame : StackFrame initial (enteredFind initial s).mem)
    (child : Discv5.CandidateFind.X86_64.Frame (enteredFind initial s) t.mem) :
    StackFrame initial t.mem := by
  refine ⟨?_, ?_⟩
  · intro p outside
    rw [child p (fun hit => outside (find_stack_inside entry ready hit)), frame.outside p outside]
  · intro i hi
    rw [← frame.saved i hi]
    apply read_word_unchanged
    intro j hj
    exact child _ (find_saved_outside entry ready hi hj)

end Discv5.CandidateInsert.X86_64
