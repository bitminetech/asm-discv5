import ImportedProofs.Secp256k1Sign.InitClockRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 29000
set_option maxHeartbeats 2000000

structure Ready (s t : CPU) (size : Addr) : Prop where
  pc : t.pc = s.pc + size
  stack : t.reg 2 = s.reg 2
  memory : t.mem = s.mem
  config : t.reg 9 = s.reg 9
  stage : t.reg 18 = s.reg 18
  output : t.reg 19 = s.reg 19

def evalArgs (ops : List Instruction) (s : CPU) := ops.foldl (fun t i => i.step t) s

def keyArgs : List Instruction :=
  [⟨.add 10 0 9,2⟩,
   ⟨.addi 11 18 32,4⟩]

theorem key_args (s : CPU) :
    let t := evalArgs keyArgs s
    Ready s t 6 ∧
    t.reg 10 = s.reg 9 ∧
    t.reg 11 = s.reg 18 + 32 := by
  refine ⟨⟨?_,?_,rfl,?_,?_,?_⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [evalArgs,keyArgs,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,BitVec.add_assoc]

def copyArgs : List Instruction :=
  [⟨.add 10 0 18,2⟩,
   ⟨.add 11 0 9,2⟩,
   ⟨.addi 12 0 32,4⟩]

theorem copy_args (s : CPU) :
    let t := evalArgs copyArgs s
    Ready s t 8 ∧
    t.reg 10 = s.reg 18 ∧
    t.reg 11 = s.reg 9 ∧
    t.reg 12 = 32 := by
  refine ⟨⟨?_,?_,rfl,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [evalArgs,copyArgs,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,BitVec.add_assoc]

def decompressArgs : List Instruction :=
  [⟨.addi 11 2 112,2⟩]

theorem decompress_args (s : CPU) :
    let t := evalArgs decompressArgs s
    Ready s t 2 ∧
    t.reg 10 = s.reg 10 ∧
    t.reg 11 = s.reg 2 + 112 := by
  refine ⟨⟨?_,?_,rfl,?_,?_,?_⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [evalArgs,decompressArgs,Instruction.step,CPU.advance,CPU.put,
    CPU.reg]

def hashArgs : List Instruction :=
  [⟨.addi 10 2 112,2⟩,
   ⟨.addi 11 0 64,4⟩,
   ⟨.addi 12 18 72,4⟩,
   ⟨.addi 13 0 1,2⟩]

theorem hash_args (s : CPU) :
    let t := evalArgs hashArgs s
    Ready s t 12 ∧
    t.reg 10 = s.reg 2 + 112 ∧
    t.reg 11 = 64 ∧
    t.reg 12 = s.reg 18 + 72 ∧
    t.reg 13 = 1 := by
  refine ⟨⟨?_,?_,rfl,?_,?_,?_⟩,?_,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [evalArgs,hashArgs,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,BitVec.add_assoc]

def identityArgs : List Instruction :=
  [⟨.add 10 0 18,2⟩,
   ⟨.auipc 11 (-4096),4⟩,
   ⟨.addi 11 11 600,4⟩,
   ⟨.addi 12 0 2,2⟩,
   ⟨.auipc 13 (-4096),4⟩,
   ⟨.addi 13 13 592,4⟩,
   ⟨.addi 14 0 2,2⟩]

theorem identity_args (s : CPU) :
    let t := evalArgs identityArgs s
    Ready s t 22 ∧
    t.reg 10 = s.reg 18 ∧
    t.reg 11 = s.pc - 3494 ∧
    t.reg 12 = 2 ∧
    t.reg 13 = s.pc - 3492 ∧
    t.reg 14 = 2 := by
  refine ⟨⟨?_,?_,rfl,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [evalArgs,identityArgs,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,BitVec.add_assoc,BitVec.sub_eq_add_neg]

def publicArgs : List Instruction :=
  [⟨.add 10 0 18,2⟩,
   ⟨.auipc 11 (-4096),4⟩,
   ⟨.addi 11 11 598,4⟩,
   ⟨.addi 12 0 9,2⟩,
   ⟨.addi 13 18 32,4⟩,
   ⟨.addi 14 0 33,4⟩]

theorem public_args (s : CPU) :
    let t := evalArgs publicArgs s
    Ready s t 20 ∧
    t.reg 10 = s.reg 18 ∧
    t.reg 11 = s.pc - 3496 ∧
    t.reg 12 = 9 ∧
    t.reg 13 = s.reg 18 + 32 ∧
    t.reg 14 = 33 := by
  refine ⟨⟨?_,?_,rfl,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [evalArgs,publicArgs,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,BitVec.add_assoc,BitVec.sub_eq_add_neg]

def endpointArgs : List Instruction :=
  [⟨.add 10 0 18,2⟩,
   ⟨.addi 11 9 80,4⟩]

theorem endpoint_args (s : CPU) :
    let t := evalArgs endpointArgs s
    Ready s t 6 ∧
    t.reg 10 = s.reg 18 ∧
    t.reg 11 = s.reg 9 + 80 := by
  refine ⟨⟨?_,?_,rfl,?_,?_,?_⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [evalArgs,endpointArgs,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,BitVec.add_assoc]

def buildArgs : List Instruction :=
  [⟨.add 10 0 18,2⟩]

theorem build_args (s : CPU) :
    let t := evalArgs buildArgs s
    Ready s t 2 ∧
    t.reg 10 = s.reg 18 := by
  refine ⟨⟨?_,?_,rfl,?_,?_,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [evalArgs,buildArgs,Instruction.step,CPU.advance,CPU.put,
    CPU.reg]

def publishArgs : List Instruction :=
  [⟨.add 10 0 19,2⟩,
   ⟨.add 11 0 18,2⟩,
   ⟨.addi 12 0 4096,2⟩,
   ⟨.addi 12 12 (-2000),4⟩]

theorem publish_args (s : CPU) :
    let t := evalArgs publishArgs s
    Ready s t 10 ∧
    t.reg 10 = s.reg 19 ∧
    t.reg 11 = s.reg 18 ∧
    t.reg 12 = 2096 := by
  refine ⟨⟨?_,?_,rfl,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [evalArgs,publishArgs,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,BitVec.add_assoc]

def clearArgs : List Instruction :=
  [⟨.addi 11 0 241664,4⟩,
   ⟨.addi 11 11 1632,4⟩]

theorem clear_args (s : CPU) :
    let t := evalArgs clearArgs s
    Ready s t 8 ∧
    t.reg 10 = s.reg 10 ∧
    t.reg 11 = 243296 := by
  refine ⟨⟨?_,?_,rfl,?_,?_,?_⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [evalArgs,clearArgs,Instruction.step,CPU.advance,CPU.put,
    CPU.reg,BitVec.add_assoc]

def clearNative : List Crypto.AES128CTR.RISCV64.Op :=
  [.core (.core (.core (.lui 11 241664))),ordinary ⟨.addi 11 11 1632,4⟩]

theorem clear_projected (s : CPU) :
    clearNative.foldl (fun t op => op.step t) s = evalArgs clearArgs s := by
  simp [clearNative,evalArgs,clearArgs,ordinary,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.reg]

theorem args_decoded (l : LinkLayout) (a b : Bool) :
    let project := fun (xs : List Discv5.LogDistance.RISCV64.Site) =>
      xs.map (fun i => aesInstruction (i.encoding.width,i.instr))
    project (block l a b (.args .publicKey)) = keyArgs.map (some ∘ ordinary) ∧
    project (block l a b (.args .secret)) = copyArgs.map (some ∘ ordinary) ∧
    project (block l a b (.args .decompress)) = decompressArgs.map (some ∘ ordinary) ∧
    project (block l a b (.args .hash)) = hashArgs.map (some ∘ ordinary) ∧
    project ((block l a b (.args .identity)).drop 4) = identityArgs.map (some ∘ ordinary) ∧
    project (block l a b (.args .publicEntry)) = publicArgs.map (some ∘ ordinary) ∧
    project (block l a b (.args .endpoint)) = endpointArgs.map (some ∘ ordinary) ∧
    project (block l a b (.args .build)) = buildArgs.map (some ∘ ordinary) ∧
    project (block l a b (.args .publish)) = publishArgs.map (some ∘ ordinary) ∧
    project (block l a b (.args .clear)) = clearNative.map some := by
  cases l <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.Init.RISCV64
