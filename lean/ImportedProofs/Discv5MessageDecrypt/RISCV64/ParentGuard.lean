import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentSetup
import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentSubtract
import Reference.Discv5MessageDecrypt

namespace Discv5.MessageDecrypt.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (dataTrace)

set_option linter.unusedSimpArgs false

def guardFirst : Instruction := ⟨.branch .ltu 22 21 84, 4⟩
def guardMin : Instruction := ⟨.addi 17 0 17, 2⟩
def guardShort : Instruction := ⟨.branch .ltu 22 17 74, 4⟩
def guardMax : Instruction := ⟨.addi 17 0 1304, 4⟩
def guardLong : Instruction := ⟨.branch .ltu 17 22 66, 4⟩

def guardExit (s : CPU) : CPU :=
  let first := guardFirst.step s
  if (s.reg 22#5).toNat < (s.reg 21#5).toNat then first else
  let count := guardMin.step (reduced first)
  let small := guardShort.step count
  if (count.reg 22#5).toNat < 17 then small else
  guardLong.step (guardMax.step small)

theorem guard_fields (s : CPU) :
    (guardExit s).pc = (if (s.reg 22#5).toNat < (s.reg 21#5).toNat ∨
      (s.reg 22#5 - s.reg 21#5).toNat < 17 ∨ 1304 < (s.reg 22#5 - s.reg 21#5).toNat then
        s.pc + 84#64 else s.pc + 22#64) ∧
    (guardExit s).mem = s.mem := by
  by_cases under : (s.reg 22#5).toNat < (s.reg 21#5).toNat
  · simp [guardExit, guardFirst, Instruction.step, Branch.taken, BitVec.ult, under]
  · by_cases short : (s.reg 22#5 - s.reg 21#5).toNat < 17
    · simp [guardExit, guardFirst, guardMin, guardShort, Instruction.step, Branch.taken, BitVec.ult,
        under, short, reduced, reg_put, reg_zero, BitVec.add_assoc, -BitVec.toNat_sub]
    · by_cases long : 1304 < (s.reg 22#5 - s.reg 21#5).toNat <;>
        simp [guardExit, guardFirst, guardMin, guardShort, guardMax, guardLong, Instruction.step,
          Branch.taken, BitVec.ult, under, short, long, reduced, reg_put, reg_zero, BitVec.add_assoc, -BitVec.toNat_sub]

theorem guard_uses_matching_packet {packet clear header} (decoded : DecodedPrefix packet clear header)
    (s : CPU) (packetCount : (s.reg 22#5).toNat = packet.size)
    (headerCount : (s.reg 21#5).toNat = header.associated.size) :
    (s.reg 22#5 - s.reg 21#5).toNat = (sealed packet header).size ∧
    (guardExit s).pc =
      if (sealed packet header).size < 17 then s.pc + 84#64 else s.pc + 22#64 := by
  have enough : (s.reg 21#5).toNat ≤ (s.reg 22#5).toNat := by
    rw [packetCount, headerCount]
    exact decoded.associated_bounds.2.2
  have sealedCount : (s.reg 22#5 - s.reg 21#5).toNat = (sealed packet header).size := by
    rw [BitVec.toNat_sub_of_le enough, packetCount, headerCount, decoded.sealed_size.1]
  have result := (guard_fields s).1
  rw [sealedCount] at result
  simpa only [Nat.not_lt_of_ge enough, decoded.long_unreachable, false_or, or_false] using
    And.intro sealedCount result

#print axioms guard_uses_matching_packet

private theorem guardBranchRegister (s : CPU) (test : Branch) (x y r : Reg) (imm : Addr) :
    ((⟨.branch test x y imm, 4⟩ : Instruction).step s).reg r = s.reg r := by
  change (if test.taken (s.reg x) (s.reg y) then { s with pc := s.pc + imm } else s.advance 4).reg r = s.reg r
  split <;> rfl

theorem guard_keeps_register (s : CPU) (r : Reg) (minmax : r ≠ 17) (count : r ≠ 22) :
    (guardExit s).reg r = s.reg r := by
  have first (r : Reg) : (guardFirst.step s).reg r = s.reg r :=
    guardBranchRegister s .ltu 22 21 r 84
  have subtract : (reduced (guardFirst.step s)).reg r = s.reg r := by
    by_cases zero : r = 0
    · subst r; rfl
    · simp only [reduced, reg_put, if_neg zero, if_neg count, reg_advance, first]
  unfold guardExit
  dsimp only
  split
  · exact first r
  · have min : (guardMin.step (reduced (guardFirst.step s))).reg r = s.reg r := by
      by_cases zero : r = 0
      · subst r; rfl
      · change (((reduced (guardFirst.step s)).advance 2).put 17 _).reg r = _
        simp only [reg_put, reg_advance, if_neg minmax, if_neg zero, subtract]
    have short : (guardShort.step (guardMin.step (reduced (guardFirst.step s)))).reg r = s.reg r :=
      (guardBranchRegister _ _ _ _ _ _).trans min
    split
    · exact short
    · have max : (guardMax.step (guardShort.step (guardMin.step (reduced (guardFirst.step s))))).reg r = s.reg r := by
        by_cases zero : r = 0
        · subst r; rfl
        · change (((guardShort.step (guardMin.step (reduced (guardFirst.step s)))).advance 4).put 17 _).reg r = _
          simp only [reg_put, reg_advance, if_neg minmax, if_neg zero, short]
      exact (guardBranchRegister _ _ _ _ _ _).trans max

theorem guard_count (s : CPU) (enough : (s.reg 21#5).toNat ≤ (s.reg 22#5).toNat) :
    (guardExit s).reg 22#5 = s.reg 22#5 - s.reg 21#5 := by
  have under := Nat.not_lt_of_ge enough
  have first : guardFirst.step s = s.advance 4 := by
    simp [guardFirst, Instruction.step, Branch.taken, BitVec.ult, under]
  unfold guardExit
  dsimp only
  rw [if_neg under]
  have word : (guardMin.step (reduced (guardFirst.step s))).reg 22#5 = s.reg 22#5 - s.reg 21#5 := by
    rw [first]
    simp [guardMin, Instruction.step, reduced, reg_put]
  have short : (guardShort.step (guardMin.step (reduced (guardFirst.step s)))).reg 22#5 =
      s.reg 22#5 - s.reg 21#5 := (guardBranchRegister _ _ _ _ _ _).trans word
  split
  · exact short
  · have max : (guardMax.step (guardShort.step (guardMin.step (reduced (guardFirst.step s))))).reg 22#5 =
        s.reg 22#5 - s.reg 21#5 := by
      change (((guardShort.step (guardMin.step (reduced (guardFirst.step s)))).advance 4).put 17#5 _).reg 22#5 = _
      simp only [reg_put, reg_advance,
        if_neg (show (22#5 : Reg) ≠ 0 by decide), if_neg (show (22#5 : Reg) ≠ 17#5 by decide), short]
    exact (guardBranchRegister _ _ _ _ _ _).trans max
end Discv5.MessageDecrypt.RISCV64
