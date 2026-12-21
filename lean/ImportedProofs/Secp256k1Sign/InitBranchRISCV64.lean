import ImportedProofs.Secp256k1Sign.InitOpenRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 38000
set_option maxHeartbeats 2500000

def keyTest : List Instruction :=
  [⟨.add 5 0 10,2⟩,⟨.addi 10 0 2,2⟩,⟨.branch .ne 5 0 242,4⟩]

def status : Instruction := ⟨.branch .ne 10 0 30,2⟩
def ok : Instruction := ⟨.addi 10 0 0,2⟩

theorem checks_decoded (l : LinkLayout) (a b : Bool) :
    let project := fun u => (block l a b u).map (fun i => aesInstruction (i.encoding.width,i.instr))
    project .checkKey = keyTest.map (some ∘ ordinary) ∧
    project .checkBuild = [some (ordinary status)] ∧
    project .ok = [some (ordinary ok)] := by
  cases l <;> exact ⟨rfl,rfl,rfl⟩

theorem key_check (s : CPU) (base : Addr) (pc : s.pc = base + 64) :
    keyTest.foldl (fun t op => op.step t) s =
      { (s.put 5 (s.reg 10)).put 10 2 with pc := base + if s.reg 10#5 = 0#64 then 72 else 310 } := by
  by_cases h : s.reg 10#5 = 0#64 <;>
    simp (config := {decide := true}) [keyTest,Instruction.step,Branch.taken,CPU.advance,pc,CPU.put,
      CPU.reg,BitVec.add_assoc] at h ⊢ <;> simp [h]

theorem status_check (s : CPU) (base : Addr) (pc : s.pc = base + 280) :
    status.step s = {s with pc := base + if s.reg 10#5 = 0#64 then 282 else 310} := by
  by_cases h : s.reg 10#5 = 0#64 <;>
    simp [status,Instruction.step,Branch.taken,CPU.advance,pc,show s.reg 0#5 = 0#64 from rfl,h,BitVec.add_assoc]

theorem success (s : CPU) : ok.step s = (s.put 10 0).advance 2 := by rfl

end Discv5.Init.RISCV64
