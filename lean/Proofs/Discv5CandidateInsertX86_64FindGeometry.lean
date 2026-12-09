import Proofs.Discv5CandidateInsertX86_64FindImage
import Proofs.Discv5CandidateInsertX86_64EqualLift

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 4096

theorem find_equal_separate {a : Authority} {s : Cpu} (entry : Entry a s) :
    (⟨equalPC s.rip, Discv5.Model.ByteEqual.Image.x86_64Bytes.length⟩ : Region).Disjoint
      ⟨findPC s.rip, Discv5.CandidateFind.Image.x86_64Bytes.length⟩ := by
  intro p left right
  have lower := entry.codeBelow
  have enat : (equalPC s.rip).toNat = s.rip.toNat - 11232 := by
    exact BitVec.toNat_sub_of_le (by change 11232 ≤ s.rip.toNat; omega)
  have fnat : (findPC s.rip).toNat = s.rip.toNat - 160 := by
    exact BitVec.toNat_sub_of_le (by change 160 ≤ s.rip.toNat; omega)
  change (equalPC s.rip).toNat ≤ p.toNat ∧ p.toNat < (equalPC s.rip).toNat + Discv5.Model.ByteEqual.Image.x86_64Bytes.length at left
  change (findPC s.rip).toNat ≤ p.toNat ∧ p.toNat < (findPC s.rip).toNat + Discv5.CandidateFind.Image.x86_64Bytes.length at right
  rw [enat] at left
  rw [fnat] at right
  have small : Discv5.Model.ByteEqual.Image.x86_64Bytes.length < 11072 := by decide
  omega

end Discv5.CandidateInsert.X86_64

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

theorem find_stack_inside {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (ready : FindCall initial s) {p : Address}
    (inside : (Discv5.CandidateFind.X86_64.stack (enteredFind initial s)).Contains p) :
    (stack initial).Contains p := by
  have sp := (enter_find entry ready).2.2.1
  have enough := entry.stackLower
  have spnat : (spillAddress initial 8).toNat = initial.regs.rsp.toNat - 64 := by
    simpa using slot_nat entry (by decide : 8 ≤ 8)
  have low : (spillAddress initial 8 - 64#64).toNat = initial.regs.rsp.toNat - 128 := by
    rw [BitVec.toNat_sub_of_le (by change 64 ≤ (spillAddress initial 8).toNat; omega), spnat]
    simp only [BitVec.toNat_ofNat]
    omega
  have originalLow : (initial.regs.rsp - 128#64).toNat = initial.regs.rsp.toNat - 128 :=
    BitVec.toNat_sub_of_le (by change 128 ≤ initial.regs.rsp.toNat; omega)
  change ((enteredFind initial s).regs.rsp - 64#64).toNat ≤ p.toNat ∧
    p.toNat < ((enteredFind initial s).regs.rsp - 64#64).toNat + 64 at inside
  change (initial.regs.rsp - 128#64).toNat ≤ p.toNat ∧
    p.toNat < (initial.regs.rsp - 128#64).toNat + 128
  rw [sp, low] at inside
  rw [originalLow]
  omega

end Discv5.CandidateInsert.X86_64
