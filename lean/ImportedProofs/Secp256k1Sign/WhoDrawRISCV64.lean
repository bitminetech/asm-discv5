import ImportedProofs.Secp256k1Sign.WhoMatchRISCV64
import ImportedProofs.Secp256k1Sign.WhoRandomRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxHeartbeats 6500000
set_option maxRecDepth 52000

def drawArgs : Sample → List Instruction
  | .key => [⟨.load .double 18 26 8,4⟩,⟨.addi 21 26 688,4⟩,⟨.add 10 0 18,2⟩,
      ⟨.addi 17 0 12288,2⟩,⟨.addi 17 17 808,4⟩,⟨.add 11 26 17,4⟩,⟨.addi 12 0 32,4⟩]
  | .iv => [⟨.add 20 0 10,2⟩,⟨.addi 5 0 1,2⟩,⟨.store .double 5 20 104,4⟩,
      ⟨.addi 5 0 2,2⟩,⟨.store .double 5 19 32,4⟩,⟨.add 10 0 18,2⟩,
      ⟨.add 11 0 19,2⟩,⟨.addi 12 0 16,2⟩]
  | .suffix => [⟨.add 10 0 18,2⟩,⟨.addi 11 19 20,4⟩,⟨.addi 12 0 8,2⟩]

def publicArgs : List Instruction :=
  [⟨.addi 17 0 12288,2⟩,⟨.addi 17 17 808,4⟩,⟨.add 10 26 17,4⟩,
   ⟨.addi 17 0 12288,2⟩,⟨.addi 17 17 840,4⟩,⟨.add 11 26 17,4⟩]

theorem draw_decoded (l : LinkLayout) (d : Sample) :
    (block l (.args d.edge)).map (fun site => aesInstruction (site.encoding.width,site.instr)) =
      (drawArgs d).map (some ∘ ordinary) := by cases l <;> cases d <;> rfl

theorem public_decoded (l : LinkLayout) :
    (block l (.args .publicKey)).map (fun site => aesInstruction (site.encoding.width,site.instr)) =
      publicArgs.map (some ∘ ordinary) := by cases l <;> rfl

def prepareDraw (s : CPU) (d : Sample) := (drawArgs d).foldl (fun t i => i.step t) s

theorem draw_key (s : CPU) :
    let t := prepareDraw s .key
    t.pc = s.pc + 24 ∧ t.mem = s.mem ∧ t.reg 2 = s.reg 2 ∧ t.reg 26 = s.reg 26 ∧
    t.reg 9 = s.reg 9 ∧ t.reg 18 = s.mem.read64 (s.reg 26 + 8) ∧
    t.reg 21 = s.reg 26 + 688 ∧ t.reg 10 = t.reg 18 ∧
    t.reg 11 = s.reg 26 + 13096 ∧ t.reg 12 = 32 := by
  simp (config := {decide := true}) [prepareDraw,drawArgs,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,CPU.write,Width.load,BitVec.add_assoc]

theorem public_key (s : CPU) :
    let t := publicArgs.foldl (fun q i => i.step q) s
    t.pc = s.pc + 20 ∧ t.mem = s.mem ∧ t.reg 2 = s.reg 2 ∧ t.reg 26 = s.reg 26 ∧
    t.reg 9 = s.reg 9 ∧ t.reg 18 = s.reg 18 ∧ t.reg 21 = s.reg 21 ∧
    t.reg 10 = s.reg 26 + 13096 ∧ t.reg 11 = s.reg 26 + 13128 := by
  simp (config := {decide := true}) [publicArgs,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,CPU.write,BitVec.add_assoc]

theorem draw_iv (s : CPU) :
    let t := prepareDraw s .iv
    t.pc = s.pc + 20 ∧ t.reg 2 = s.reg 2 ∧ t.reg 26 = s.reg 26 ∧
    t.reg 9 = s.reg 9 ∧ t.reg 18 = s.reg 18 ∧ t.reg 19 = s.reg 19 ∧ t.reg 20 = s.reg 10 ∧
    t.mem = ((s.mem.write64 (s.reg 10 + 104) 1).write64 (s.reg 19 + 32) 2) ∧
    t.reg 10 = s.reg 18 ∧ t.reg 11 = s.reg 19 ∧ t.reg 12 = 16 := by
  simp (config := {decide := true}) [prepareDraw,drawArgs,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,CPU.write,Width.store,BitVec.add_assoc]

theorem draw_suffix (s : CPU) :
    let t := prepareDraw s .suffix
    t.pc = s.pc + 8 ∧ t.mem = s.mem ∧ t.reg 2 = s.reg 2 ∧ t.reg 26 = s.reg 26 ∧
    t.reg 9 = s.reg 9 ∧ t.reg 18 = s.reg 18 ∧ t.reg 19 = s.reg 19 ∧ t.reg 20 = s.reg 20 ∧
    t.reg 10 = s.reg 18 ∧ t.reg 11 = s.reg 19 + 20 ∧ t.reg 12 = 8 := by
  simp (config := {decide := true}) [prepareDraw,drawArgs,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,CPU.write,BitVec.add_assoc]

end Discv5.OnWhoareyou.RISCV64
