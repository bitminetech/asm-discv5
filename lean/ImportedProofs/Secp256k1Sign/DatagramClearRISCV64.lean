import ImportedProofs.Secp256k1Sign.DatagramFamilyRISCV64

namespace Discv5.OnDatagram.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

def clear : List Instruction := [⟨.store .word 0 26 52,4⟩,⟨.store .double 0 26 56,4⟩]

theorem clear_decoded (l : LinkLayout) :
    (block l .clear).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      clear.map (some ∘ ordinary) := by cases l <;> rfl

theorem clear_effect (s : CPU) :
    let t := applyArgs clear s
    let p := s.reg 26
    t.pc = s.pc + 8 ∧ t.reg 2 = s.reg 2 ∧ t.reg 9 = s.reg 9 ∧ t.reg 26 = p ∧
    t.mem = (s.mem.write32 (p+52) 0).write64 (p+56) 0 := by
  simp (config := {decide := true}) [applyArgs,clear,Instruction.step,Width.store,CPU.write,
    CPU.reg,CPU.advance,BitVec.add_assoc]

end Discv5.OnDatagram.RISCV64
