import ImportedProofs.Secp256k1Sign.StepAddressGuardRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 3000
set_option maxHeartbeats 550000

theorem keyEmpty_effect (s : CPU) (base : Word) (pc : s.pc = base+260) :
    let t := execute (keyEmpty.map ordinary) s
    t.pc = base+(if s.mem.read64 (s.reg 22+16) = 0 then 530 else 268) ∧
    t.reg 28 = s.mem.read64 (s.reg 22+16) ∧ Guarded s t := by
  have run : execute (keyEmpty.map ordinary) s =
      keyEmpty.foldl (fun u i => i.step u) s := rfl
  rw [run]
  simp (config := {decide := true}) [keyEmpty,Instruction.step,Branch.taken,Width.load,
    CPU.advance,CPU.put,CPU.reg,pc,BitVec.add_assoc]
  split <;> simp_all
  all_goals
    refine ⟨⟨rfl,?_,?_,fun r lo hi => ?_⟩,?_,?_⟩
    · simp [CPU.reg]
    · simp [CPU.reg]
    · have h28 : 28 ≠ r.toNat := by omega
      simp [CPU.reg,h28]
    · simp [CPU.reg]
    · simp [CPU.reg]

theorem keyCap_effect (s : CPU) (base : Word) (pc : s.pc = base+268) :
    let t := execute (keyCap.map ordinary) s
    t.pc = base+(if 16 < s.reg 28 then 530 else 274) ∧
    t.reg 28 = s.reg 28 ∧ Guarded s t := by
  have run : execute (keyCap.map ordinary) s =
      keyCap.foldl (fun u i => i.step u) s := rfl
  rw [run]
  simp (config := {decide := true}) [keyCap,Instruction.step,Branch.taken,
    CPU.advance,CPU.put,CPU.reg,pc,BitVec.add_assoc,BitVec.ult,BitVec.lt_def]
  split <;> simp_all
  all_goals
    refine ⟨⟨rfl,?_,?_,fun r lo hi => ?_⟩,?_,?_⟩
    · simp [CPU.reg]
    · simp [CPU.reg]
    · have h17 : 17 ≠ r.toNat := by omega
      simp [CPU.reg,h17]
    · simp [CPU.reg]
    · simp [CPU.reg]

theorem valueCap_effect (s : CPU) (base : Word) (pc : s.pc = base+274) :
    let t := execute (valueCap.map ordinary) s
    t.pc = base+(if 64 < s.mem.read64 (s.reg 22+40) then 530 else 286) ∧
    t.reg 29 = s.mem.read64 (s.reg 22+40) ∧ t.reg 28 = s.reg 28 ∧ Guarded s t := by
  have run : execute (valueCap.map ordinary) s =
      valueCap.foldl (fun u i => i.step u) s := rfl
  rw [run]
  simp (config := {decide := true}) [valueCap,Instruction.step,Branch.taken,Width.load,
    CPU.advance,CPU.put,CPU.reg,pc,BitVec.add_assoc,BitVec.ult,BitVec.lt_def]
  split <;> simp_all
  all_goals
    refine ⟨⟨rfl,?_,?_,fun r lo hi => ?_⟩,?_,?_⟩
    · simp [CPU.reg]
    · simp [CPU.reg]
    · have h29 : 29 ≠ r.toNat := by omega
      have h17 : 17 ≠ r.toNat := by omega
      simp [CPU.reg,h29,h17]
    · simp [CPU.reg]
    · simp [CPU.reg]

def valueFitShift (delta : Word) : List Instruction :=
  [⟨.addi 30 6 delta,4⟩,
   ⟨.branch .ltu 30 29 240,4⟩]

theorem valueFitShift_effect (delta : Word) (s : CPU) (base : Word) (pc : s.pc = base+286) :
    let t := execute ((valueFitShift delta).map ordinary) s
    t.pc = base+(if s.reg 6 + delta < s.reg 29 then 530 else 294) ∧
    t.reg 28 = s.reg 28 ∧ Guarded s t := by
  have run : execute ((valueFitShift delta).map ordinary) s =
      (valueFitShift delta).foldl (fun u i => i.step u) s := rfl
  rw [run]
  simp (config := {decide := true}) [valueFitShift,Instruction.step,Branch.taken,
    CPU.advance,CPU.put,CPU.reg,pc,BitVec.add_assoc,BitVec.ult,BitVec.lt_def]
  split <;> simp_all
  all_goals
    refine ⟨⟨rfl,?_,?_,fun r lo hi => ?_⟩,?_,?_⟩
    · simp [CPU.reg]
    · simp [CPU.reg]
    · have h30 : 30 ≠ r.toNat := by omega
      simp [CPU.reg,h30]
    · simp [CPU.reg]
    · simp [CPU.reg]

theorem valueFit_effect (s : CPU) (base : Word) (pc : s.pc = base+286) :
    let t := execute (valueFit.map ordinary) s
    t.pc = base+(if s.reg 6 + (-48) < s.reg 29 then 530 else 294) ∧
    t.reg 28 = s.reg 28 ∧ Guarded s t :=
  valueFitShift_effect (-48) s base pc

theorem keySetup_effect (s : CPU) (base : Word) (pc : s.pc = base+294) :
    let t := execute (keySetup.map ordinary) s
    t.pc = base+300 ∧
    t.reg 10 = s.reg 22+24 ∧ t.reg 11 = s.reg 28 ∧ Frame s t := by
  have run : execute (keySetup.map ordinary) s =
      keySetup.foldl (fun u i => i.step u) s := rfl
  rw [run]
  simp (config := {decide := true}) [keySetup,Instruction.step,CPU.advance,CPU.put,CPU.reg,
    pc,BitVec.add_assoc]
  refine ⟨rfl,by simp [CPU.reg],by simp [CPU.reg],fun r lo hi => ?_⟩
  have h10 : 10 ≠ r.toNat := by omega
  have h11 : 11 ≠ r.toNat := by omega
  simp [CPU.reg,h10,h11]

end Discv5.Step.RISCV64
