import ImportedProofs.Secp256k1Sign.DatagramClearX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

def packetArgs : List Instr :=
  [⟨.lea .q .rbp (fromReg .r15 8080),7⟩,
     ⟨.mov .q (.reg .rax) (.mem (fromReg .rbx 48)),4⟩,
     ⟨.mov .q (.mem (fromReg .rbp 16)) (.reg .rax),4⟩,
     ⟨.mov .q (.mem (fromReg .rbp 0)) (.imm 1304),8⟩,
     ⟨.mov .q (.mem (fromReg .rbp 8)) (.imm 24),8⟩,
     ⟨.lea .q .rdi (fromReg .rbp 24),4⟩,
     ⟨.lea .q .rsi (fromReg .rbx 56),4⟩,
     ⟨.mov .q (.reg .rdx) (.mem (fromReg .rbx 48)),4⟩]

theorem packet_decoded (l : LinkLayout) : block l .packet = packetArgs := rfl

theorem packet_effect (s : Cpu) (ok : s.ms = none) :
    let t := execute packetArgs s
    let p := s.regs.get .r15
    let n := s.mem.readSize .q (s.regs.get .rbx+48)
    t.rip = s.rip + 43 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .r15 = p ∧
    t.regs.get .rbp = p + 8080 ∧
    t.mem = ((s.mem.writeSize .q (p+8096) n).writeSize .q (p+8080) 1304).writeSize .q (p+8088) 24 ∧
    t.regs.get .rdi = p+8104 ∧ t.regs.get .rsi = s.regs.get .rbx+56 ∧
    t.regs.get .rdx = t.mem.readSize .q (s.regs.get .rbx+48) := by
  simp only [packetArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [step_lea .q .rbp _ ok rfl,step_mov_reg_mem .q .rax _ (by exact ok) rfl,
    step_mov_mem_reg .q _ .rax (by exact ok) rfl,store_imm _ _ 1304 _ (by exact ok) rfl,
    store_imm _ _ 24 _ (by exact ok) rfl,step_lea .q .rdi _ (by exact ok) rfl,
    step_lea .q .rsi _ (by exact ok) rfl,step_mov_reg_mem .q .rdx _ (by exact ok) rfl]
  simp (config := {decide := true}) [ok,Ea.offset,Ea.addr,fromReg,Cpu.getReg,Value.writeView_q,
    Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

def decodeArgs : List Instr :=
  [move .rdi .rbp,
     ⟨.mov .q (.reg .rsi) (.mem (fromReg .r15 8)),4⟩,
     ⟨.bin .add .q (.reg .rsi) (.imm 72),4⟩,
     ⟨.lea .q .rdx (fromReg .r15 136),7⟩]

theorem decode_decoded (l : LinkLayout) : block l .decode = decodeArgs := rfl

theorem decode_effect (s : Cpu) (ok : s.ms = none) :
    let t := execute decodeArgs s
    let p := s.regs.get .r15
    t.rip = s.rip + 18 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .r15 = p ∧ t.regs.get .rdi = s.regs.get .rbp ∧
    t.regs.get .rsi = s.mem.readSize .q (p+8) + 72 ∧ t.regs.get .rdx = p+136 := by
  simp only [decodeArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [move_effect _ .rdi .rbp ok,step_mov_reg_mem .q .rsi _ (by exact ok) rfl,
    step_add_reg_op .q .rsi false (.imm 72) (by exact ok) rfl,
    step_lea .q .rdx _ (by exact ok) rfl]
  simp (config := {decide := true}) [ok,Ea.offset,Ea.addr,fromReg,Cpu.getReg,Cpu.readOperand,
    Flags.addResult,Flags.add,Flags.fromResult,Value.writeView_q,Value.trunc_q,
    Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

end Discv5.OnDatagram.X86_64
