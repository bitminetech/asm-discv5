import ImportedProofs.Secp256k1Sign.WhoPacketRISCV64
import ImportedProofs.Secp256k1Sign.WhoSequenceRISCV64


namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxHeartbeats 6500000
set_option maxRecDepth 52000

def attachArgs : List Instruction :=
  [⟨.addi 6 19 200,4⟩,
   ⟨.store .double 0 6 16,4⟩,
   ⟨.addi 17 0 324,4⟩,
   ⟨.store .double 17 6 0,4⟩,
   ⟨.addi 17 0 24,2⟩,
   ⟨.store .double 17 6 8,4⟩,
   ⟨.load .double 5 26 224,4⟩,
   ⟨.load .double 6 18 104,4⟩]

theorem attach_decoded (l : LinkLayout) :
    ((block l (.test .attach)).take 8).map (fun site => aesInstruction (site.encoding.width,site.instr)) =
      attachArgs.map (some ∘ ordinary) := by cases l <;> rfl

theorem prepare_attach (s : CPU) :
    let t := attachArgs.foldl (fun q i => i.step q) s
    t.pc = s.pc + 30 ∧
    t.mem = (((s.mem.write64 (s.reg 19 + 216) 0).write64 (s.reg 19 + 200) 324).write64 (s.reg 19 + 208) 24) ∧
    t.reg 2 = s.reg 2 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 9 = s.reg 9 ∧
    t.reg 18 = s.reg 18 ∧
    t.reg 21 = s.reg 21 ∧
    t.reg 19 = s.reg 19 ∧
    t.reg 20 = s.reg 20 ∧
    t.reg 5 = t.mem.read64 (s.reg 26 + 224) ∧
    t.reg 6 = t.mem.read64 (s.reg 18 + 104) := by
  simp (config := {decide := true}) [attachArgs,List.foldl_cons,List.foldl_nil,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,CPU.write,Width.load,Width.store,BitVec.add_assoc]

end Discv5.OnWhoareyou.RISCV64
