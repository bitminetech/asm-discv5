import ImportedProofs.Secp256k1Sign.StepBodyPathRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def keyTest : List Instruction :=
  [⟨.add 5 0 10,2⟩,⟨.addi 10 0 3,2⟩,⟨.branch .ne 5 0 222,4⟩]
def keyDone : List Instruction := [⟨.jump 36,2⟩]

theorem key_decoded (l : LinkLayout) :
    (((sites l).drop 97).take 4).map (fun i => (i.offset,aesInstruction (i.encoding.width,i.instr))) =
      [304,306,308,312].zip ((keyTest ++ keyDone).map (some ∘ ordinary)) := by
  cases l <;> decide +kernel

theorem key_test (s : CPU) (base : Word) (pc : s.pc = base+304) :
    let t := execute (keyTest.map ordinary) s
    t.pc = base+(if s.reg 10 = 0 then 312 else 530) ∧
    t.reg 10 = 3 ∧ Frame s t := by
  have run : execute (keyTest.map ordinary) s =
      keyTest.foldl (fun u i => i.step u) s := rfl
  rw [run]
  simp (config := {decide := true}) [keyTest,Instruction.step,Branch.taken,CPU.advance,
    CPU.put,CPU.reg,pc,BitVec.add_assoc]
  split <;> simp_all
  all_goals
    refine ⟨rfl,by simp [CPU.reg],by simp [CPU.reg],fun r lo hi => ?_⟩
    have h5 : 5 ≠ r.toNat := by omega
    have h10 : 10 ≠ r.toNat := by omega
    simp [CPU.reg,h5,h10]

def keyPath (result : Word) :=
  if result = 0 then (keyTest.map ordinary) ++ (keyDone.map ordinary) else (keyTest.map ordinary)

theorem key_path (s : CPU) (base : Word) (pc : s.pc = base+304) :
    let t := execute (keyPath (s.reg 10)) s
    t.pc = base+(if s.reg 10 == 0 then 348 else 530) ∧
    t.reg 10 = 3 ∧ Frame s t := by
  obtain ⟨p,err,f⟩ := key_test s base pc
  unfold keyPath
  by_cases h : s.reg 10 = 0
  · rw [if_pos h] at p
    rw [if_pos h,run_append,if_pos (beq_iff_eq.mpr h)]
    refine ⟨?_,err,f.memory,f.stack,f.node,f.args⟩
    change (execute (keyTest.map ordinary) s).pc + 36 = _
    rw [p,BitVec.add_assoc]; rfl
  · rw [if_neg h] at p
    rw [if_neg h,if_neg (mt beq_iff_eq.mp h)]
    exact ⟨p,err,f⟩

end Discv5.Step.RISCV64
