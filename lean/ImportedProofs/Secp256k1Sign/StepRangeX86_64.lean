import ImportedProofs.Secp256k1Sign.StepOpenX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def start (s : Cpu) := s.mem.readSize .q (s.regs.r12 + 8) + s.regs.r12
def count (s : Cpu) := s.mem.readSize .q (s.regs.r12 + 16)
def stop (s : Cpu) := start s + count s

def locals (s : Cpu) :=
  (s.mem.writeSize .q s.regs.rsp (stop s)).writeSize .q (s.regs.rsp + 8) 0

structure Range (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 29
  live : t.ms = none
  direction : t.flags.df = s.flags.df
  memory : t.mem = locals s
  args : t.regs = (s.regs.set .r15 (start s)).set .rax (stop s)

private theorem zero (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.mem (fromReg .rsp 8)) (.imm 0),9⟩ s =
      {s with rip := s.rip + 9, mem := s.mem.writeSize .q (s.regs.rsp+8) 0} := by
  simp [step,live,Cpu.readOperand,Cpu.writeOperand,Cpu.stopped,wellFormed2,Operand.isMem,
    Cpu.writeMem,Cpu.setRip,Ea.addr,Ea.offset,fromReg,Regs.get,Operand.locked]

theorem range_effect (s : Cpu) (live : s.ms = none) : Range s (execute rangeCode s) := by
  simp only [rangeCode,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem .q .r15 _ live rfl,step_add_reg_reg .q .r15 .r12 (by exact live),
    step_mov_reg_mem .q .rax _ (by exact live) rfl,step_add_reg_reg .q .rax .r15 (by exact live),
    step_mov_mem_reg .q _ .rax (by exact live) rfl,zero _ (by exact live)]
  constructor
  · simp [BitVec.add_assoc]
  · exact live
  · rfl
  all_goals
    simp [locals,stop,start,count,Regs.get,Regs.set,Cpu.getReg,Ea.addr,Ea.offset,
      fromReg,Value.writeView_q,Value.trunc_q,Flags.addResult]
    rw [BitVec.add_comm (s.mem.readSize .q (s.regs.r12 + 16#64))]

end Discv5.Step.X86_64
