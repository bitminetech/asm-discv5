import ImportedProofs.Secp256k1Sign.WhoDrawRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxHeartbeats 6500000
set_option maxRecDepth 52000

def copyLocalArgs : List Instruction :=
  [⟨.addi 17 0 12288,2⟩,
   ⟨.addi 17 17 (-1272),4⟩,
   ⟨.add 10 26 17,4⟩,
   ⟨.addi 11 18 72,4⟩,
   ⟨.addi 12 0 32,4⟩]

theorem copy_local_decoded (l : LinkLayout) :
    (block l (.args .copyLocal)).map (fun site => aesInstruction (site.encoding.width,site.instr)) =
      copyLocalArgs.map (some ∘ ordinary) := by cases l <;> rfl

theorem prepare_copy_local (s : CPU) :
    let t := copyLocalArgs.foldl (fun q i => i.step q) s
    t.pc = s.pc + 18 ∧
    t.mem = s.mem ∧
    t.reg 2 = s.reg 2 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 9 = s.reg 9 ∧
    t.reg 18 = s.reg 18 ∧
    t.reg 21 = s.reg 21 ∧
    t.reg 10 = s.reg 26 + 11016 ∧
    t.reg 11 = s.reg 18 + 72 ∧
    t.reg 12 = 32 := by
  simp (config := {decide := true}) [copyLocalArgs,List.foldl_cons,List.foldl_nil,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,CPU.write,BitVec.add_assoc]

def copyRemoteArgs : List Instruction :=
  [⟨.add 11 0 9,2⟩,
   ⟨.addi 12 0 32,4⟩]

theorem copy_remote_decoded (l : LinkLayout) :
    (block l (.args .copyRemote)).map (fun site => aesInstruction (site.encoding.width,site.instr)) =
      copyRemoteArgs.map (some ∘ ordinary) := by cases l <;> rfl

theorem prepare_copy_remote (s : CPU) :
    let t := copyRemoteArgs.foldl (fun q i => i.step q) s
    t.pc = s.pc + 6 ∧
    t.mem = s.mem ∧
    t.reg 2 = s.reg 2 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 9 = s.reg 9 ∧
    t.reg 18 = s.reg 18 ∧
    t.reg 21 = s.reg 21 ∧
    t.reg 10 = s.reg 10 ∧
    t.reg 11 = s.reg 9 ∧
    t.reg 12 = 32 := by
  simp (config := {decide := true}) [copyRemoteArgs,List.foldl_cons,List.foldl_nil,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,CPU.write,BitVec.add_assoc]

def deriveArgs : List Instruction :=
  [⟨.addi 17 0 12288,2⟩,
   ⟨.addi 17 17 808,4⟩,
   ⟨.add 10 26 17,4⟩,
   ⟨.addi 11 9 32,4⟩,
   ⟨.add 12 0 21,2⟩,
   ⟨.addi 17 0 12288,2⟩,
   ⟨.addi 17 17 (-1272),4⟩,
   ⟨.add 13 26 17,4⟩,
   ⟨.addi 17 0 12288,2⟩,
   ⟨.addi 17 17 776,4⟩,
   ⟨.add 14 26 17,4⟩]

theorem derive_decoded (l : LinkLayout) :
    (block l (.args .derive)).map (fun site => aesInstruction (site.encoding.width,site.instr)) =
      deriveArgs.map (some ∘ ordinary) := by cases l <;> rfl

theorem prepare_derive (s : CPU) :
    let t := deriveArgs.foldl (fun q i => i.step q) s
    t.pc = s.pc + 36 ∧
    t.mem = s.mem ∧
    t.reg 2 = s.reg 2 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 9 = s.reg 9 ∧
    t.reg 18 = s.reg 18 ∧
    t.reg 21 = s.reg 21 ∧
    t.reg 10 = s.reg 26 + 13096 ∧
    t.reg 11 = s.reg 9 + 32 ∧
    t.reg 12 = s.reg 21 ∧
    t.reg 13 = s.reg 26 + 11016 ∧
    t.reg 14 = s.reg 26 + 13064 := by
  simp (config := {decide := true}) [deriveArgs,List.foldl_cons,List.foldl_nil,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,CPU.write,BitVec.add_assoc]

def signArgs : List Instruction :=
  [⟨.addi 19 26 1200,4⟩,
   ⟨.add 10 0 18,2⟩,
   ⟨.add 11 0 21,2⟩,
   ⟨.addi 17 0 12288,2⟩,
   ⟨.addi 17 17 840,4⟩,
   ⟨.add 12 26 17,4⟩,
   ⟨.add 13 0 9,2⟩,
   ⟨.addi 14 19 96,4⟩]

theorem sign_decoded (l : LinkLayout) :
    (block l (.args .sign)).map (fun site => aesInstruction (site.encoding.width,site.instr)) =
      signArgs.map (some ∘ ordinary) := by cases l <;> rfl

theorem prepare_sign (s : CPU) :
    let t := signArgs.foldl (fun q i => i.step q) s
    t.pc = s.pc + 24 ∧
    t.mem = s.mem ∧
    t.reg 2 = s.reg 2 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 9 = s.reg 9 ∧
    t.reg 18 = s.reg 18 ∧
    t.reg 21 = s.reg 21 ∧
    t.reg 10 = s.reg 18 ∧
    t.reg 11 = s.reg 21 ∧
    t.reg 12 = s.reg 26 + 13128 ∧
    t.reg 13 = s.reg 9 ∧
    t.reg 14 = s.reg 26 + 1296 ∧
    t.reg 19 = s.reg 26 + 1200 := by
  simp (config := {decide := true}) [signArgs,List.foldl_cons,List.foldl_nil,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,CPU.write,BitVec.add_assoc]

def copyPointArgs : List Instruction :=
  [⟨.addi 10 19 160,4⟩,
   ⟨.addi 17 0 12288,2⟩,
   ⟨.addi 17 17 840,4⟩,
   ⟨.add 11 26 17,4⟩,
   ⟨.addi 12 0 33,4⟩]

theorem copy_point_decoded (l : LinkLayout) :
    (block l (.args .copyPoint)).map (fun site => aesInstruction (site.encoding.width,site.instr)) =
      copyPointArgs.map (some ∘ ordinary) := by cases l <;> rfl

theorem prepare_copy_point (s : CPU) :
    let t := copyPointArgs.foldl (fun q i => i.step q) s
    t.pc = s.pc + 18 ∧
    t.mem = s.mem ∧
    t.reg 2 = s.reg 2 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 9 = s.reg 9 ∧
    t.reg 18 = s.reg 18 ∧
    t.reg 21 = s.reg 21 ∧
    t.reg 19 = s.reg 19 ∧
    t.reg 10 = s.reg 19 + 160 ∧
    t.reg 11 = s.reg 26 + 13128 ∧
    t.reg 12 = 33 := by
  simp (config := {decide := true}) [copyPointArgs,List.foldl_cons,List.foldl_nil,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,CPU.write,BitVec.add_assoc]

def installArgs : List Instruction :=
  [⟨.add 10 0 26,2⟩,
   ⟨.add 11 0 9,2⟩,
   ⟨.addi 12 9 72,4⟩,
   ⟨.addi 17 0 12288,2⟩,
   ⟨.addi 17 17 776,4⟩,
   ⟨.add 13 26 17,4⟩,
   ⟨.addi 17 0 12288,2⟩,
   ⟨.addi 17 17 792,4⟩,
   ⟨.add 14 26 17,4⟩]

theorem install_decoded (l : LinkLayout) :
    (block l (.args .install)).map (fun site => aesInstruction (site.encoding.width,site.instr)) =
      installArgs.map (some ∘ ordinary) := by cases l <;> rfl

theorem prepare_install (s : CPU) :
    let t := installArgs.foldl (fun q i => i.step q) s
    t.pc = s.pc + 28 ∧
    t.mem = s.mem ∧
    t.reg 2 = s.reg 2 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 9 = s.reg 9 ∧
    t.reg 18 = s.reg 18 ∧
    t.reg 21 = s.reg 21 ∧
    t.reg 19 = s.reg 19 ∧
    t.reg 10 = s.reg 26 ∧
    t.reg 11 = s.reg 9 ∧
    t.reg 12 = s.reg 9 + 72 ∧
    t.reg 13 = s.reg 26 + 13064 ∧
    t.reg 14 = s.reg 26 + 13080 := by
  simp (config := {decide := true}) [installArgs,List.foldl_cons,List.foldl_nil,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,CPU.write,BitVec.add_assoc]

def copyIdArgs : List Instruction :=
  [⟨.addi 10 19 40,4⟩,
   ⟨.addi 11 18 72,4⟩,
   ⟨.addi 12 0 32,4⟩]

theorem copy_id_decoded (l : LinkLayout) :
    (block l (.args .copyId)).map (fun site => aesInstruction (site.encoding.width,site.instr)) =
      copyIdArgs.map (some ∘ ordinary) := by cases l <;> rfl

theorem prepare_copy_id (s : CPU) :
    let t := copyIdArgs.foldl (fun q i => i.step q) s
    t.pc = s.pc + 12 ∧
    t.mem = s.mem ∧
    t.reg 2 = s.reg 2 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 9 = s.reg 9 ∧
    t.reg 18 = s.reg 18 ∧
    t.reg 20 = s.reg 20 ∧
    t.reg 19 = s.reg 19 ∧
    t.reg 10 = s.reg 19 + 40 ∧
    t.reg 11 = s.reg 18 + 72 ∧
    t.reg 12 = 32 := by
  simp (config := {decide := true}) [copyIdArgs,List.foldl_cons,List.foldl_nil,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,CPU.write,BitVec.add_assoc]

end Discv5.OnWhoareyou.RISCV64
