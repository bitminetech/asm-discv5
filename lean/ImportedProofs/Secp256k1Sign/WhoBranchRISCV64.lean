import ImportedProofs.Secp256k1Sign.RecordLocalRISCV64
import ImportedProofs.Secp256k1Sign.WhoBlocksRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 55000
set_option maxHeartbeats 3400000

def foundTest : Instruction := ⟨.branch .eq 10 0 472,4⟩

theorem found_decoded (l : LinkLayout) :
    (block l (.test .found)).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      [some (ordinary foundTest)] := by
  cases l <;> rfl

theorem found_check (s : CPU) (base : Addr) (pc : s.pc = base + 38) :
    foundTest.step s = {s with pc := base + if s.reg 10#5 = 0#64 then 510 else 42} := by
  by_cases h : s.reg 10#5 = 0#64 <;>
    simp (config := {decide := true}) [foundTest,Instruction.step,Branch.taken,CPU.advance,pc,CPU.reg,BitVec.add_assoc] at h ⊢ <;> simp [h]

def keyTest : Instruction := ⟨.branch .ne 10 0 404,4⟩

theorem key_decoded (l : LinkLayout) :
    (block l (.test .key)).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      [some (ordinary keyTest)] := by
  cases l <;> rfl

theorem key_check (s : CPU) (base : Addr) (pc : s.pc = base + 106) :
    keyTest.step s = {s with pc := base + if s.reg 10#5 = 0#64 then 110 else 510} := by
  by_cases h : s.reg 10#5 = 0#64 <;>
    simp (config := {decide := true}) [keyTest,Instruction.step,Branch.taken,CPU.advance,pc,CPU.reg,BitVec.add_assoc] at h ⊢ <;> simp [h]

def derivedTest : Instruction := ⟨.branch .ne 10 0 328,4⟩

theorem derived_decoded (l : LinkLayout) :
    (block l (.test .derived)).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      [some (ordinary derivedTest)] := by
  cases l <;> rfl

theorem derived_check (s : CPU) (base : Addr) (pc : s.pc = base + 182) :
    derivedTest.step s = {s with pc := base + if s.reg 10#5 = 0#64 then 186 else 510} := by
  by_cases h : s.reg 10#5 = 0#64 <;>
    simp (config := {decide := true}) [derivedTest,Instruction.step,Branch.taken,CPU.advance,pc,CPU.reg,BitVec.add_assoc] at h ⊢ <;> simp [h]

def signedTest : Instruction := ⟨.branch .ne 10 0 296,4⟩

theorem signed_decoded (l : LinkLayout) :
    (block l (.test .signed)).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      [some (ordinary signedTest)] := by
  cases l <;> rfl

theorem signed_check (s : CPU) (base : Addr) (pc : s.pc = base + 214) :
    signedTest.step s = {s with pc := base + if s.reg 10#5 = 0#64 then 218 else 510} := by
  by_cases h : s.reg 10#5 = 0#64 <;>
    simp (config := {decide := true}) [signedTest,Instruction.step,Branch.taken,CPU.advance,pc,CPU.reg,BitVec.add_assoc] at h ⊢ <;> simp [h]

def encodedTest : Instruction := ⟨.branch .ne 10 0 52,2⟩

theorem encoded_decoded (l : LinkLayout) :
    (block l (.test .encoded)).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      [some (ordinary encodedTest)] := by
  cases l <;> rfl

theorem encoded_check (s : CPU) (base : Addr) (pc : s.pc = base + 458) :
    encodedTest.step s = {s with pc := base + if s.reg 10#5 = 0#64 then 460 else 510} := by
  by_cases h : s.reg 10#5 = 0#64 <;>
    simp (config := {decide := true}) [encodedTest,Instruction.step,Branch.taken,CPU.advance,pc,CPU.reg,BitVec.add_assoc] at h ⊢ <;> simp [h]

end Discv5.OnWhoareyou.RISCV64
