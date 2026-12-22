import ImportedProofs.Secp256k1Sign.StepFieldsRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def remaining (s : CPU) := s.reg 23 - s.reg 22
def sizeWord (s : CPU) := s.mem.read64 (s.reg 22)
def kindWord (s : CPU) := s.mem.read64 (s.reg 22+8)

theorem remaining_effect (s : CPU) (base : Word) (pc : s.pc = base+74) :
    let t := execute remainingCode s
    t.pc = base + (if remaining s < 16 then 530 else 84) ∧
    t.reg 5 = remaining s ∧ t.reg 10 = s.reg 10 ∧ Kept s t := by
  let u := (s.advance 4).put 5 (remaining s)
  let v := (⟨.addi 17 0 16,2⟩ : Instruction).step u
  change (let t := (⟨.branch .ltu 5 17 450,4⟩ : Instruction).step v
          t.pc = _ ∧ t.reg 5 = _ ∧ t.reg 10 = _ ∧ Kept s t)
  simp (config := {decide := true}) [u,v,remaining,Instruction.step,Branch.taken,CPU.advance,CPU.reg,CPU.put,
    pc,BitVec.add_assoc,BitVec.ult,BitVec.lt_def]
  split <;> simp_all
  all_goals
    constructor
    · rfl
    · simp [CPU.reg]
    · simp [CPU.reg]
    · intro r hr
      simp [CPU.reg,Vector.getElem_set]
      split_ifs <;> first | rfl | omega

theorem size_effect (s : CPU) (base : Word) (pc : s.pc = base+84) :
    let t := execute sizeCode s
    t.pc = base + (if sizeWord s < 16 then 530 else 94) ∧
    t.reg 6 = sizeWord s ∧ t.reg 5 = s.reg 5 ∧ t.reg 10 = s.reg 10 ∧ Kept s t := by
  let u := (⟨.load .double 6 22 0,4⟩ : Instruction).step s
  let v := (⟨.addi 17 0 16,2⟩ : Instruction).step u
  change (let t := (⟨.branch .ltu 6 17 440,4⟩ : Instruction).step v
          t.pc = _ ∧ t.reg 6 = _ ∧ t.reg 5 = _ ∧ t.reg 10 = _ ∧ Kept s t)
  simp (config := {decide := true}) [u,v,sizeWord,Width.load,Instruction.step,Branch.taken,CPU.advance,CPU.reg,CPU.put,
    pc,BitVec.add_assoc,BitVec.ult,BitVec.lt_def]
  split <;> simp_all
  all_goals
    constructor
    · rfl
    · simp [CPU.reg]
    · simp [CPU.reg]
    · intro r hr
      simp [CPU.reg,Vector.getElem_set]
      split_ifs <;> first | rfl | omega

theorem alignment_effect (s : CPU) (base : Word) (pc : s.pc = base+94) :
    let t := execute alignCode s
    t.pc = base + (if s.reg 6 &&& 7 ≠ 0 then 530 else 102) ∧
    t.reg 6 = s.reg 6 ∧ t.reg 5 = s.reg 5 ∧ t.reg 10 = s.reg 10 ∧ Kept s t := by
  let u := (⟨.andi 7 6 7,4⟩ : Instruction).step s
  change (let t := (⟨.branch .ne 7 0 432,4⟩ : Instruction).step u
          t.pc = _ ∧ t.reg 6 = _ ∧ t.reg 5 = _ ∧ t.reg 10 = _ ∧ Kept s t)
  simp (config := {decide := true}) [u,ne_eq,Instruction.step,Branch.taken,CPU.advance,CPU.reg,CPU.put,
    pc,BitVec.add_assoc]
  split <;> simp_all
  all_goals
    constructor
    · rfl
    · simp [CPU.reg]
    · simp [CPU.reg]
    · intro r hr
      simp [CPU.reg,Vector.getElem_set]
      split_ifs <;> first | rfl | omega

theorem bound_effect (s : CPU) (base : Word) (pc : s.pc = base+102) :
    let t := execute boundCode s
    t.pc = base + (if s.reg 5 < s.reg 6 then 530 else 106) ∧
    t.reg 6 = s.reg 6 ∧ t.reg 10 = s.reg 10 ∧ Kept s t := by
  change (let t := (⟨.branch .ltu 5 6 428,4⟩ : Instruction).step s
          t.pc = _ ∧ t.reg 6 = _ ∧ t.reg 10 = _ ∧ Kept s t)
  simp (config := {decide := true}) [Instruction.step,Branch.taken,CPU.advance,CPU.reg,
    pc,BitVec.add_assoc,BitVec.ult,BitVec.lt_def]
  split <;> simp_all <;> exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩

theorem kind_effect (s : CPU) (base : Word) (pc : s.pc = base+106) :
    let t := execute kindCode s
    t.pc = base+110 ∧ t.reg 7 = kindWord s ∧ t.reg 6 = s.reg 6 ∧
    t.reg 10 = s.reg 10 ∧ Kept s t := by
  change (let t := (⟨.load .double 7 22 8,4⟩ : Instruction).step s
          t.pc = _ ∧ t.reg 7 = _ ∧ t.reg 6 = _ ∧ t.reg 10 = _ ∧ Kept s t)
  simp (config := {decide := true}) [kindWord,Instruction.step,Width.load,CPU.advance,
    CPU.put,CPU.reg,pc,BitVec.add_assoc]
  refine ⟨rfl,by simp [CPU.reg],by simp [CPU.reg],fun r hr => ?_⟩
  simp [CPU.reg,Vector.getElem_set]
  split_ifs <;> first | rfl | omega

end Discv5.Step.RISCV64
