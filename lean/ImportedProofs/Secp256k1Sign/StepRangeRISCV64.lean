import ImportedProofs.Secp256k1Sign.StepOpenRISCV64
import ImportedProofs.Secp256k1Sign.StepRoomRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def scratchTest : List Instruction :=
  [⟨.load .double 5 20 0,4⟩,⟨.addi 17 0 65536,2⟩,⟨.branch .ltu 5 17 484,4⟩]

def rangeCode : List Instruction :=
  [⟨.load .double 5 19 8,4⟩,⟨.add 22 19 5,4⟩,⟨.load .double 5 19 16,4⟩,
   ⟨.add 23 22 5,4⟩,⟨.addi 24 0 0,2⟩]

theorem range_decoded (l : LinkLayout) :
    (((sites l).drop 20).take 8).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      (scratchTest ++ rangeCode).map (some ∘ ordinary) := by cases l <;> decide +kernel

def scratchSize (s : CPU) := (s.mem.read64 (s.reg 20)).toNat

theorem scratch_effect (s : CPU) (base : Word) (pc : s.pc = base+40) :
    let t := execute (scratchTest.map ordinary) s
    t.pc = base + (if scratchSize s < 65536 then 530 else 50) ∧
    t.reg 10 = s.reg 10 ∧ Kept s t := by
  change (let t := scratchTest.foldl (fun u i => i.step u) s
          t.pc = _ ∧ t.reg 10 = _ ∧ Kept s t)
  simp (config := {decide := true}) [scratchTest,scratchSize,Instruction.step,Branch.taken,
    Width.load,CPU.advance,CPU.reg,CPU.put,pc,BitVec.add_assoc,BitVec.ult]
  split <;> simp_all
  all_goals
    constructor
    · rfl
    · simp [CPU.reg]
    · simp [CPU.reg]
    · intro r hr
      simp [CPU.reg,Vector.getElem_set]
      split_ifs <;> first | rfl | omega

def start (s : CPU) := s.reg 19 + s.mem.read64 (s.reg 19 + 8)
def count (s : CPU) := s.mem.read64 (s.reg 19 + 16)

structure Range (s t : CPU) : Prop where
  pc : t.pc = s.pc + 18
  stack : t.reg 2 = s.reg 2
  memory : t.mem = s.mem
  node : t.reg 9 = s.reg 9
  args : ∀ r : Reg, 18 ≤ r.toNat → r.toNat < 22 → t.reg r = s.reg r
  cursor : t.reg 22 = start s
  stop : t.reg 23 = start s + count s
  total : t.reg 24 = 0

theorem range_effect (s : CPU) : Range s (execute (rangeCode.map ordinary) s) := by
  change Range s (rangeCode.foldl (fun u i => i.step u) s)
  constructor
  case args =>
    intro r lo hi
    simp [rangeCode,Instruction.step,CPU.advance,CPU.put,CPU.reg,Vector.getElem_set]
    split_ifs <;> first | rfl | omega
  all_goals simp (config := {decide := true}) [rangeCode,start,count,Instruction.step,
    Width.load,CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc]

end Discv5.Step.RISCV64
