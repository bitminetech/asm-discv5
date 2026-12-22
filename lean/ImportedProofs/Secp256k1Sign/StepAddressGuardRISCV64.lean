import ImportedProofs.Secp256k1Sign.StepPacketGuardRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 3000
set_option maxHeartbeats 550000

def nodeFitShift (delta : Word) : List Instruction :=
  [⟨.load .double 28 22 16,4⟩,
   ⟨.addi 29 6 delta,4⟩,
   ⟨.branch .ltu 29 28 348,4⟩]

theorem nodeFitShift_effect (delta : Word) (s : CPU) (base : Word) (pc : s.pc = base+174) :
    let t := execute ((nodeFitShift delta).map ordinary) s
    t.pc = base+(if s.reg 6 + delta < s.mem.read64 (s.reg 22+16) then 530 else 186) ∧
    Guarded s t := by
  have run : execute ((nodeFitShift delta).map ordinary) s =
      (nodeFitShift delta).foldl (fun u i => i.step u) s := rfl
  rw [run]
  simp (config := {decide := true}) [nodeFitShift,Instruction.step,Branch.taken,Width.load,
    CPU.advance,CPU.put,CPU.reg,pc,BitVec.add_assoc,BitVec.ult,BitVec.lt_def]
  split <;> simp_all
  all_goals
    refine ⟨⟨rfl,?_,?_,fun r lo hi => ?_⟩,?_,?_⟩
    · simp [CPU.reg]
    · simp [CPU.reg]
    · have h28 : 28 ≠ r.toNat := by omega
      have h29 : 29 ≠ r.toNat := by omega
      simp [CPU.reg,h28,h29]
    · simp [CPU.reg]
    · simp [CPU.reg]

theorem nodeFit_effect (s : CPU) (base : Word) (pc : s.pc = base+174) :
    let t := execute (nodeFit.map ordinary) s
    t.pc = base+(if s.reg 6 + (-24) < s.mem.read64 (s.reg 22+16) then 530 else 186) ∧
    Guarded s t :=
  nodeFitShift_effect (-24) s base pc

theorem nodeDone_effect (s : CPU) (base : Word) (pc : s.pc = base+186) :
    let t := execute (nodeDone.map ordinary) s
    t.pc = base+348 ∧
    Guarded s t := by
  refine ⟨?_,⟨rfl,rfl,rfl,fun _ _ _ => rfl⟩,rfl,rfl⟩
  change s.pc + 162 = _
  rw [pc,BitVec.add_assoc]; rfl

theorem endpointV4_effect (s : CPU) (base : Word) (pc : s.pc = base+218) :
    let t := execute (endpointV4.map ordinary) s
    t.pc = base+(if s.mem.read64 (s.reg 22+24) = 4 then 234 else 228) ∧
    t.reg 28 = s.mem.read64 (s.reg 22+24) ∧ Guarded s t := by
  have run : execute (endpointV4.map ordinary) s =
      endpointV4.foldl (fun u i => i.step u) s := rfl
  rw [run]
  simp (config := {decide := true}) [endpointV4,Instruction.step,Branch.taken,Width.load,
    CPU.advance,CPU.put,CPU.reg,pc,BitVec.add_assoc]
  split <;> simp_all
  all_goals
    refine ⟨⟨rfl,?_,?_,fun r lo hi => ?_⟩,?_,?_⟩
    · simp [CPU.reg]
    · simp [CPU.reg]
    · have h28 : 28 ≠ r.toNat := by omega
      have h17 : 17 ≠ r.toNat := by omega
      simp [CPU.reg,h28,h17]
    · simp [CPU.reg]
    · simp [CPU.reg]

theorem endpointV6_effect (s : CPU) (base : Word) (pc : s.pc = base+228) :
    let t := execute (endpointV6.map ordinary) s
    t.pc = base+(if s.reg 28 ≠ 6 then 530 else 234) ∧
    Guarded s t := by
  have run : execute (endpointV6.map ordinary) s =
      endpointV6.foldl (fun u i => i.step u) s := rfl
  rw [run]
  simp (config := {decide := true}) [endpointV6,Instruction.step,Branch.taken,
    CPU.advance,CPU.put,CPU.reg,pc,BitVec.add_assoc,ne_eq]
  split <;> simp_all
  all_goals
    refine ⟨⟨rfl,?_,?_,fun r lo hi => ?_⟩,?_,?_⟩
    · simp [CPU.reg]
    · simp [CPU.reg]
    · have h17 : 17 ≠ r.toNat := by omega
      simp [CPU.reg,h17]
    · simp [CPU.reg]
    · simp [CPU.reg]

theorem portFit_effect (s : CPU) (base : Word) (pc : s.pc = base+234) :
    let t := execute (portFit.map ordinary) s
    t.pc = base+(if 65536 ≤ s.mem.read64 (s.reg 22+16) then 530 else 244) ∧
    Guarded s t := by
  have run : execute (portFit.map ordinary) s =
      portFit.foldl (fun u i => i.step u) s := rfl
  rw [run]
  simp (config := {decide := true}) [portFit,Instruction.step,Branch.taken,Width.load,
    CPU.advance,CPU.put,CPU.reg,pc,BitVec.add_assoc,BitVec.ult,BitVec.le_def]
  split <;> simp_all
  all_goals
    refine ⟨⟨rfl,?_,?_,fun r lo hi => ?_⟩,?_,?_⟩
    · simp [CPU.reg]
    · simp [CPU.reg]
    · have h28 : 28 ≠ r.toNat := by omega
      have h17 : 17 ≠ r.toNat := by omega
      simp [CPU.reg,h28,h17]
    · simp [CPU.reg]
    · simp [CPU.reg]

theorem endpointDone_effect (s : CPU) (base : Word) (pc : s.pc = base+244) :
    let t := execute (endpointDone.map ordinary) s
    t.pc = base+348 ∧
    Guarded s t := by
  refine ⟨?_,⟨rfl,rfl,rfl,fun _ _ _ => rfl⟩,rfl,rfl⟩
  change s.pc + 104 = _
  rw [pc,BitVec.add_assoc]; rfl

end Discv5.Step.RISCV64
