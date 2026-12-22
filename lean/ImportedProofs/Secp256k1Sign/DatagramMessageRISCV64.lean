import ImportedProofs.Secp256k1Sign.DatagramStatusRISCV64

namespace Discv5.OnDatagram.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

def resetArgs : List Instruction :=
  [⟨.addi 17 0 4096,2⟩,⟨.addi 17 17 1376,4⟩,⟨.add 6 26 17,4⟩,
   ⟨.store .double 0 6 16,4⟩,⟨.addi 17 0 1304,4⟩,⟨.store .double 17 6 0,4⟩,
   ⟨.addi 17 0 24,2⟩,⟨.store .double 17 6 8,4⟩,⟨.load .double 19 26 168,4⟩,
   ⟨.add 10 0 26,2⟩,⟨.branch .ne 19 0 10,4⟩]

def testChallenge : List Instruction :=
  [⟨.addi 17 0 1,2⟩,⟨.branch .ne 19 17 10,4⟩]

theorem message_decoded (l : LinkLayout) :
    (block l .message).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      resetArgs.map (some ∘ ordinary) := by cases l <;> rfl

theorem challenge_decoded (l : LinkLayout) :
    (block l .challenge).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      testChallenge.map (some ∘ ordinary) := by cases l <;> rfl

def emptyMessage (s : CPU) :=
  let p := s.reg 26
  ((s.mem.write64 (p+5488) 0).write64 (p+5472) 1304).write64 (p+5480) 24

def flag (s : CPU) := (emptyMessage s).read64 (s.reg 26 + 168)

theorem message_effect (s : CPU) (base : Addr) (pc : s.pc = base + 132) :
    let t := applyArgs resetArgs s
    t.pc = base + (if flag s = 0 then 170 else 176) ∧ t.mem = emptyMessage s ∧
    t.reg 2 = s.reg 2 ∧ t.reg 26 = s.reg 26 ∧ t.reg 10 = s.reg 26 ∧ t.reg 19 = flag s := by
  simp (config := {decide := true}) [applyArgs,resetArgs,flag,emptyMessage,Instruction.step,Width.load,
    Width.store,Branch.taken,CPU.reg,CPU.put,CPU.write,CPU.advance,pc,BitVec.add_assoc]
  split <;> simp_all

theorem challenge_effect (s : CPU) (base : Addr) (pc : s.pc = base + 176) :
    let t := applyArgs testChallenge s
    t.pc = base + (if s.reg 19 = 1 then 182 else 188) ∧ t.mem = s.mem ∧
    t.reg 2 = s.reg 2 ∧ t.reg 26 = s.reg 26 ∧ t.reg 10 = s.reg 10 := by
  simp (config := {decide := true}) [applyArgs,testChallenge,Instruction.step,
    Branch.taken,CPU.reg,CPU.put,CPU.advance,pc,BitVec.add_assoc]
  split <;> simp_all

end Discv5.OnDatagram.RISCV64
