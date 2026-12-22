import ImportedProofs.Secp256k1Sign.WhoDrawRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxHeartbeats 6500000
set_option maxRecDepth 52000

def copyRecordArgs : List Instruction :=
  [⟨.load .double 12 18 184,4⟩,
   ⟨.store .double 12 19 216,4⟩,
   ⟨.addi 10 19 224,4⟩,
   ⟨.addi 11 18 192,4⟩]

theorem copy_record_decoded (l : LinkLayout) :
    (block l (.args .copyRecord)).map (fun site => aesInstruction (site.encoding.width,site.instr)) =
      copyRecordArgs.map (some ∘ ordinary) := by cases l <;> rfl

theorem prepare_copy_record (s : CPU) :
    let t := copyRecordArgs.foldl (fun q i => i.step q) s
    t.pc = s.pc + 16 ∧
    t.mem = (s.mem.write64 (s.reg 19 + 216) (s.mem.read64 (s.reg 18 + 184))) ∧
    t.reg 2 = s.reg 2 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 9 = s.reg 9 ∧
    t.reg 18 = s.reg 18 ∧
    t.reg 21 = s.reg 21 ∧
    t.reg 19 = s.reg 19 ∧
    t.reg 20 = s.reg 20 ∧
    t.reg 10 = s.reg 19 + 224 ∧
    t.reg 11 = s.reg 18 + 192 ∧
    t.reg 12 = s.mem.read64 (s.reg 18 + 184) := by
  simp (config := {decide := true}) [copyRecordArgs,List.foldl_cons,List.foldl_nil,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,CPU.write,Width.load,Width.store,BitVec.add_assoc]

def encodeArgs : List Instruction :=
  [⟨.addi 17 0 8192,2⟩,
   ⟨.addi 17 17 (-1416),4⟩,
   ⟨.add 6 26 17,4⟩,
   ⟨.store .double 0 6 16,4⟩,
   ⟨.addi 17 0 1304,4⟩,
   ⟨.store .double 17 6 0,4⟩,
   ⟨.addi 17 0 24,2⟩,
   ⟨.store .double 17 6 8,4⟩,
   ⟨.add 10 0 19,2⟩,
   ⟨.add 11 0 9,2⟩,
   ⟨.addi 12 20 72,4⟩,
   ⟨.addi 17 0 4096,2⟩,
   ⟨.addi 17 17 1376,4⟩,
   ⟨.add 13 26 17,4⟩,
   ⟨.addi 17 0 8192,2⟩,
   ⟨.addi 17 17 (-1416),4⟩,
   ⟨.add 14 26 17,4⟩]

theorem encode_decoded (l : LinkLayout) :
    (block l (.args .encode)).map (fun site => aesInstruction (site.encoding.width,site.instr)) =
      encodeArgs.map (some ∘ ordinary) := by cases l <;> rfl

theorem prepare_encode (s : CPU) :
    let t := encodeArgs.foldl (fun q i => i.step q) s
    t.pc = s.pc + 56 ∧
    t.mem = (((s.mem.write64 (s.reg 26 + 6792) 0).write64 (s.reg 26 + 6776) 1304).write64 (s.reg 26 + 6784) 24) ∧
    t.reg 2 = s.reg 2 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 9 = s.reg 9 ∧
    t.reg 18 = s.reg 18 ∧
    t.reg 21 = s.reg 21 ∧
    t.reg 19 = s.reg 19 ∧
    t.reg 20 = s.reg 20 ∧
    t.reg 10 = s.reg 19 ∧
    t.reg 11 = s.reg 9 ∧
    t.reg 12 = s.reg 20 + 72 ∧
    t.reg 13 = s.reg 26 + 5472 ∧
    t.reg 14 = s.reg 26 + 6776 := by
  simp (config := {decide := true}) [encodeArgs,List.foldl_cons,List.foldl_nil,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,CPU.write,Width.load,Width.store,BitVec.add_assoc]

def resendArgs : List Instruction :=
  [⟨.addi 5 0 2,2⟩,
   ⟨.store .byte 5 9 124,4⟩,
   ⟨.load .double 5 26 24,4⟩,
   ⟨.addi 5 5 1000,4⟩,
   ⟨.store .double 5 9 128,4⟩,
   ⟨.add 10 0 26,2⟩,
   ⟨.add 11 0 9,2⟩]

theorem resend_decoded (l : LinkLayout) :
    (block l (.args .resend)).map (fun site => aesInstruction (site.encoding.width,site.instr)) =
      resendArgs.map (some ∘ ordinary) := by cases l <;> rfl

theorem prepare_resend (s : CPU) :
    let t := resendArgs.foldl (fun q i => i.step q) s
    t.pc = s.pc + 22 ∧
    t.mem = ((s.mem.write8 (s.reg 9 + 124) 2).write64 (s.reg 9 + 128) ((s.mem.write8 (s.reg 9 + 124) 2).read64 (s.reg 26 + 24) + 1000)) ∧
    t.reg 2 = s.reg 2 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 9 = s.reg 9 ∧
    t.reg 18 = s.reg 18 ∧
    t.reg 21 = s.reg 21 ∧
    t.reg 19 = s.reg 19 ∧
    t.reg 20 = s.reg 20 ∧
    t.reg 10 = s.reg 26 ∧
    t.reg 11 = s.reg 9 := by
  simp (config := {decide := true}) [resendArgs,List.foldl_cons,List.foldl_nil,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,CPU.write,Width.load,Width.store,BitVec.add_assoc]

end Discv5.OnWhoareyou.RISCV64
