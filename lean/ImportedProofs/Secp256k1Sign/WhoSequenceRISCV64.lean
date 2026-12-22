import ImportedProofs.Secp256k1Sign.WhoPendingRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 36000

def sequenceTest : Instruction := ⟨.branch .geu 5 6 24,4⟩

theorem sequence_decoded (l : LinkLayout) :
    ((block l (.test .attach)).drop 8).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      [some (ordinary sequenceTest)] := by
  cases l <;> rfl

theorem sequence_check (s : CPU) (base : Addr) (pc : s.pc = base + 366) :
    sequenceTest.step s =
      {s with pc := base + if (s.reg 5).toNat < (s.reg 6).toNat then 370 else 390} := by
  simp (config := {decide := true}) [sequenceTest,Instruction.step,Branch.taken,CPU.advance,pc,BitVec.add_assoc]
  by_cases h : (s.reg 5#5).toNat < (s.reg 6#5).toNat <;> simp [BitVec.ult,h]

end Discv5.OnWhoareyou.RISCV64
