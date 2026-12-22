import ImportedProofs.Secp256k1Sign.DatagramClearRISCV64

namespace Discv5.OnDatagram.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

def packetArgs : List Instruction :=
  [⟨.addi 17 0 8192,2⟩,⟨.addi 17 17 (-112),4⟩,⟨.add 18 26 17,4⟩,
   ⟨.load .double 5 9 48,4⟩,⟨.store .double 5 18 16,4⟩,⟨.addi 17 0 1304,4⟩,
   ⟨.store .double 17 18 0,4⟩,⟨.addi 17 0 24,2⟩,⟨.store .double 17 18 8,4⟩,
   ⟨.addi 10 18 24,4⟩,⟨.addi 11 9 56,4⟩,⟨.load .double 12 9 48,2⟩]

theorem packet_decoded (l : LinkLayout) :
    (block l .packet).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      packetArgs.map (some ∘ ordinary) := by cases l <;> rfl

theorem packet_effect (s : CPU) :
    let t := applyArgs packetArgs s
    let p := s.reg 26
    let n := s.mem.read64 (s.reg 9+48)
    t.pc = s.pc + 42 ∧ t.reg 2 = s.reg 2 ∧ t.reg 9 = s.reg 9 ∧ t.reg 26 = p ∧
      t.reg 18 = p + 8080 ∧
      t.mem = ((s.mem.write64 (p+8096) n).write64 (p+8080) 1304).write64 (p+8088) 24 ∧
      t.reg 10 = p+8104 ∧ t.reg 11 = s.reg 9+56 ∧ t.reg 12 = t.mem.read64 (s.reg 9+48) := by
  simp (config := {decide := true}) [applyArgs,packetArgs,Instruction.step,Width.store,Width.load,
    CPU.reg,CPU.put,CPU.write,CPU.advance,BitVec.add_assoc]

def decodeArgs : List Instruction :=
  [⟨.add 10 0 18,2⟩,⟨.load .double 5 26 8,4⟩,⟨.addi 11 5 72,4⟩,⟨.addi 12 26 136,4⟩]

theorem decode_decoded (l : LinkLayout) :
    (block l .decode).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      decodeArgs.map (some ∘ ordinary) := by cases l <;> rfl

theorem decode_effect (s : CPU) :
    let t := applyArgs decodeArgs s
    let p := s.reg 26
    t.pc = s.pc + 14 ∧ t.mem = s.mem ∧ t.reg 2 = s.reg 2 ∧ t.reg 26 = p ∧
      t.reg 10 = s.reg 18 ∧ t.reg 11 = s.mem.read64 (p+8) + 72 ∧ t.reg 12 = p+136 := by
  simp (config := {decide := true}) [applyArgs,decodeArgs,Instruction.step,Width.load,
    CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]

end Discv5.OnDatagram.RISCV64
