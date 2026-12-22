import ImportedProofs.Secp256k1Sign.StepSimpleRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def shellLow : List Instruction :=
  [⟨.addi 17 0 7,2⟩,⟨.branch .ltu 7 17 198,4⟩]

theorem shell_low (s : CPU) (base : Word) (pc : s.pc = base+330) :
    let u := execute ((shellLow).map ordinary) s
    u.pc = base + (if s.reg 7 < 7 then 530 else 336) ∧
    u.reg 6 = s.reg 6 ∧ u.reg 7 = s.reg 7 ∧ u.reg 10 = s.reg 10 ∧ Kept s u := by
  change (let u := shellLow.foldl (fun v i => i.step v) s
          u.pc = _ ∧ u.reg 6 = _ ∧ u.reg 7 = _ ∧ u.reg 10 = _ ∧ Kept s u)
  simp (config := {decide := true}) [shellLow,Instruction.step,Branch.taken,BitVec.ult,
    CPU.advance,CPU.reg,CPU.put,pc,BitVec.add_assoc,BitVec.lt_def]
  split <;> simp_all
  all_goals
    refine ⟨rfl,by simp [CPU.reg],by simp [CPU.reg],fun r hr => ?_⟩
    simp [CPU.reg,Vector.getElem_set]
    split_ifs <;> first | rfl | omega

def shellHigh : List Instruction :=
  [⟨.addi 17 0 8,2⟩,⟨.branch .ltu 17 7 192,4⟩]

theorem shell_high (s : CPU) (base : Word) (pc : s.pc = base+336) :
    let u := execute ((shellHigh).map ordinary) s
    u.pc = base + (if 8 < s.reg 7 then 530 else 342) ∧
    u.reg 6 = s.reg 6 ∧ u.reg 7 = s.reg 7 ∧ u.reg 10 = s.reg 10 ∧ Kept s u := by
  change (let u := shellHigh.foldl (fun v i => i.step v) s
          u.pc = _ ∧ u.reg 6 = _ ∧ u.reg 7 = _ ∧ u.reg 10 = _ ∧ Kept s u)
  simp (config := {decide := true}) [shellHigh,Instruction.step,Branch.taken,BitVec.ult,
    CPU.advance,CPU.reg,CPU.put,pc,BitVec.add_assoc,BitVec.lt_def]
  split <;> simp_all
  all_goals
    refine ⟨rfl,by simp [CPU.reg],by simp [CPU.reg],fun r hr => ?_⟩
    simp [CPU.reg,Vector.getElem_set]
    split_ifs <;> first | rfl | omega

def shellSize : List Instruction :=
  [⟨.addi 17 0 24,2⟩,⟨.branch .ltu 6 17 186,4⟩]

theorem shell_size (s : CPU) (base : Word) (pc : s.pc = base+342) :
    let u := execute ((shellSize).map ordinary) s
    u.pc = base + (if s.reg 6 < 24 then 530 else 348) ∧
    u.reg 6 = s.reg 6 ∧ u.reg 7 = s.reg 7 ∧ u.reg 10 = s.reg 10 ∧ Kept s u := by
  change (let u := shellSize.foldl (fun v i => i.step v) s
          u.pc = _ ∧ u.reg 6 = _ ∧ u.reg 7 = _ ∧ u.reg 10 = _ ∧ Kept s u)
  simp (config := {decide := true}) [shellSize,Instruction.step,Branch.taken,BitVec.ult,
    CPU.advance,CPU.reg,CPU.put,pc,BitVec.add_assoc,BitVec.lt_def]
  split <;> simp_all
  all_goals
    refine ⟨rfl,by simp [CPU.reg],by simp [CPU.reg],fun r hr => ?_⟩
    simp [CPU.reg,Vector.getElem_set]
    split_ifs <;> first | rfl | omega

theorem shell_decoded (l : LinkLayout) :
    (((sites l).drop 106).take 6).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      (shellLow ++ shellHigh ++ shellSize).map (some ∘ ordinary) := by cases l <;> decide +kernel

end Discv5.Step.RISCV64
