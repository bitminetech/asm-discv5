import ImportedProofs.Secp256k1Sign.DatagramPacketRISCV64

namespace Discv5.OnDatagram.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

def statusTest : Instruction := ⟨.branch .ne 10 0 62,2⟩

theorem status_decoded (l : LinkLayout) :
    (block l .status).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      [some (ordinary statusTest)] := by
  cases l <;> rfl

theorem status_check (s : CPU) (base : Addr) (pc : s.pc = base + 130) :
    statusTest.step s = {s with pc := base + if s.reg 10#5 = 0#64 then 132 else 192} := by
  by_cases h : s.reg 10#5 = 0#64 <;>
    simp (config := {decide := true}) [statusTest,Instruction.step,Branch.taken,CPU.advance,pc,CPU.reg,BitVec.add_assoc] at h ⊢ <;> simp [h]

def skipMessage : Instruction := ⟨.jump 18,2⟩

theorem afterMessage_decoded (l : LinkLayout) :
    (block l .afterMessage).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      [some (ordinary skipMessage)] := by cases l <;> rfl

theorem afterMessage (s : CPU) (base : Addr) (pc : s.pc = base + 174) :
    skipMessage.step s = {s with pc := base + 192} := by
  simp [skipMessage,Instruction.step,pc,BitVec.add_assoc]

def skipChallenge : Instruction := ⟨.jump 6,2⟩

theorem afterChallenge_decoded (l : LinkLayout) :
    (block l .afterChallenge).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      [some (ordinary skipChallenge)] := by cases l <;> rfl

theorem afterChallenge (s : CPU) (base : Addr) (pc : s.pc = base + 186) :
    skipChallenge.step s = {s with pc := base + 192} := by
  simp [skipChallenge,Instruction.step,pc,BitVec.add_assoc]

end Discv5.OnDatagram.RISCV64
