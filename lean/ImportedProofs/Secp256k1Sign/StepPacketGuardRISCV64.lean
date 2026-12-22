import ImportedProofs.Secp256k1Sign.StepGuardCodeRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 3000
set_option maxHeartbeats 550000

structure Frame (s t : CPU) : Prop where
  memory : t.mem = s.mem
  stack : t.reg 2 = s.reg 2
  node : t.reg 9 = s.reg 9
  args : ∀ r : Reg, 18 ≤ r.toNat → r.toNat < 28 → t.reg r = s.reg r

structure Guarded (s t : CPU) : Prop extends Frame s t where
  size : t.reg 6 = s.reg 6
  status : t.reg 10 = s.reg 10

theorem Guarded.trans {s t u : CPU} (h : Guarded s t) (k : Guarded t u) : Guarded s u :=
  ⟨⟨k.memory.trans h.memory,k.stack.trans h.stack,k.node.trans h.node,
    fun r a b => (k.args r a b).trans (h.args r a b)⟩,
    k.size.trans h.size,k.status.trans h.status⟩

theorem packetCap_effect (s : CPU) (base : Word) (pc : s.pc = base+124) :
    let t := execute (packetCap.map ordinary) s
    t.pc = base+(if 1280 < s.mem.read64 (s.reg 22+48) then 530 else 136) ∧
    t.reg 28 = s.mem.read64 (s.reg 22+48) ∧ Guarded s t := by
  have run : execute (packetCap.map ordinary) s =
      packetCap.foldl (fun u i => i.step u) s := rfl
  rw [run]
  simp (config := {decide := true}) [packetCap,Instruction.step,Branch.taken,Width.load,
    CPU.advance,CPU.put,CPU.reg,pc,BitVec.add_assoc,BitVec.ult,BitVec.lt_def]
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

def packetFitShift (delta : Word) : List Instruction :=
  [⟨.addi 29 6 delta,4⟩,
   ⟨.branch .ltu 29 28 390,4⟩]

theorem packetFitShift_effect (delta : Word) (s : CPU) (base : Word) (pc : s.pc = base+136) :
    let t := execute ((packetFitShift delta).map ordinary) s
    t.pc = base+(if s.reg 6 + delta < s.reg 28 then 530 else 144) ∧
    Guarded s t := by
  have run : execute ((packetFitShift delta).map ordinary) s =
      (packetFitShift delta).foldl (fun u i => i.step u) s := rfl
  rw [run]
  simp (config := {decide := true}) [packetFitShift,Instruction.step,Branch.taken,
    CPU.advance,CPU.put,CPU.reg,pc,BitVec.add_assoc,BitVec.ult,BitVec.lt_def]
  split <;> simp_all
  all_goals
    refine ⟨⟨rfl,?_,?_,fun r lo hi => ?_⟩,?_,?_⟩
    · simp [CPU.reg]
    · simp [CPU.reg]
    · have h29 : 29 ≠ r.toNat := by omega
      simp [CPU.reg,h29]
    · simp [CPU.reg]
    · simp [CPU.reg]

theorem packetFit_effect (s : CPU) (base : Word) (pc : s.pc = base+136) :
    let t := execute (packetFit.map ordinary) s
    t.pc = base+(if s.reg 6 + (-56) < s.reg 28 then 530 else 144) ∧
    Guarded s t :=
  packetFitShift_effect (-56) s base pc

theorem packetV4_effect (s : CPU) (base : Word) (pc : s.pc = base+144) :
    let t := execute (packetV4.map ordinary) s
    t.pc = base+(if s.mem.read64 (s.reg 22+24) = 4 then 348 else 154) ∧
    t.reg 28 = s.mem.read64 (s.reg 22+24) ∧ Guarded s t := by
  have run : execute (packetV4.map ordinary) s =
      packetV4.foldl (fun u i => i.step u) s := rfl
  rw [run]
  simp (config := {decide := true}) [packetV4,Instruction.step,Branch.taken,Width.load,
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

theorem packetV6_effect (s : CPU) (base : Word) (pc : s.pc = base+154) :
    let t := execute (packetV6.map ordinary) s
    t.pc = base+(if s.reg 28 = 6 then 348 else 160) ∧
    Guarded s t := by
  have run : execute (packetV6.map ordinary) s =
      packetV6.foldl (fun u i => i.step u) s := rfl
  rw [run]
  simp (config := {decide := true}) [packetV6,Instruction.step,Branch.taken,
    CPU.advance,CPU.put,CPU.reg,pc,BitVec.add_assoc]
  split <;> simp_all
  all_goals
    refine ⟨⟨rfl,?_,?_,fun r lo hi => ?_⟩,?_,?_⟩
    · simp [CPU.reg]
    · simp [CPU.reg]
    · have h17 : 17 ≠ r.toNat := by omega
      simp [CPU.reg,h17]
    · simp [CPU.reg]
    · simp [CPU.reg]

theorem rejectFamily_effect (s : CPU) (base : Word) (pc : s.pc = base+160) :
    let t := execute (rejectFamily.map ordinary) s
    t.pc = base+530 ∧
    Guarded s t := by
  refine ⟨?_,⟨rfl,rfl,rfl,fun _ _ _ => rfl⟩,rfl,rfl⟩
  change s.pc + 370 = _
  rw [pc,BitVec.add_assoc]; rfl

end Discv5.Step.RISCV64
