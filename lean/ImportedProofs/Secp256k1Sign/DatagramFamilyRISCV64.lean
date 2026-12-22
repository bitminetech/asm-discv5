import ImportedProofs.Secp256k1Sign.DatagramOpenRISCV64
import ImportedProofs.Secp256k1Sign.RecordBranchRISCV64

namespace Discv5.OnDatagram.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

def familyWord (s : CPU) := s.mem.read64 (s.reg 26 + 40)
def familyTest : List Instruction :=
  [⟨.load .double 5 26 40,4⟩,⟨.addi 17 0 4,2⟩,⟨.branch .ne 5 17 12,4⟩]
theorem family_decoded (l : LinkLayout) :
    (block l .family).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      familyTest.map (some ∘ ordinary) := by cases l <;> rfl

def applyArgs (ops : List Instruction) (s : CPU) := ops.foldl (fun q i => i.step q) s

theorem family_effect (s : CPU) (base : Addr) (pc : s.pc = base + 48) :
    let t := applyArgs familyTest s
    t.pc = base + (if familyWord s = 4#64 then 58 else 66) ∧ t.mem = s.mem ∧
    t.reg 2 = s.reg 2 ∧ t.reg 9 = s.reg 9 ∧ t.reg 18 = s.reg 18 ∧
    t.reg 19 = s.reg 19 ∧ t.reg 26 = s.reg 26 := by
  simp (config := {decide := true}) [applyArgs,familyTest,familyWord,Instruction.step,Branch.taken,
    Width.load,CPU.advance,CPU.reg,CPU.put,pc,BitVec.add_assoc]
  split <;> simp_all

end Discv5.OnDatagram.RISCV64
