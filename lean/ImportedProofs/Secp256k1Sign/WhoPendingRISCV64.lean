import ImportedProofs.Secp256k1Sign.WhoBranchRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 46000
set_option maxHeartbeats 3500000

def pendingTest : List Instruction :=
  [⟨.add 9 0 10,2⟩,⟨.load .byte 5 9 124,4⟩,⟨.addi 17 0 1,2⟩,⟨.branch .ne 5 17 460,4⟩]

theorem pending_decoded (l : LinkLayout) :
    (block l (.test .pending)).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      pendingTest.map (some ∘ ordinary) := by
  cases l <;> rfl

theorem pending_check (s : CPU) (base : Addr) (pc : s.pc = base + 42) :
    let t := pendingTest.foldl (fun q op => op.step q) s
    t.pc = base + (if s.mem.read8 (s.reg 10 + 124) = 1#8 then 54 else 510) ∧
      t.reg 9 = s.reg 10 ∧ t.reg 26 = s.reg 26 ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem := by
  simp (config := {decide := true}) [pendingTest,Instruction.step,Branch.taken,Width.load,
    CPU.advance,CPU.put,CPU.reg,pc,BitVec.add_assoc]
  have align : ∀ v : BitVec 8, (BitVec.setWidth 64 v = 1#64) ↔ v = 1#8 := by decide +kernel
  simp only [align]
  split <;> simp

end Discv5.OnWhoareyou.RISCV64
