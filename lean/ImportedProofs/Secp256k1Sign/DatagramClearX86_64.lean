import ImportedProofs.Secp256k1Sign.DatagramFamilyX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

theorem store_imm (s : Cpu) (a : Ea) (v : Val) (len : Nat) (live : s.ms = none)
    (lock : a.lock = false) :
    step ⟨.mov .q (.mem a) (.imm v),len⟩ s =
      {s with rip := s.rip + BitVec.ofNat 64 len, mem := s.mem.writeSize .q (a.addr s (s.rip + BitVec.ofNat 64 len)) v} := by
  simp [step,live,lock,Cpu.readOperand,Cpu.writeOperand,Cpu.stopped,wellFormed2,Operand.isMem,Cpu.writeMem,Cpu.setRip]


def clear : List Instr := [⟨.mov .d (.mem (fromReg .r15 52)) (.imm 0),8⟩,
     ⟨.mov .q (.mem (fromReg .r15 56)) (.imm 0),8⟩]

theorem clear_decoded (l : LinkLayout) : block l .clear = clear := rfl

theorem clear_effect (s : Cpu) (live : s.ms = none) :
    let p := s.regs.r15
    execute clear s = {s with rip := s.rip + 16, mem := (s.mem.writeSize .d (p+52) 0).writeSize .q (p+56) 0} := by
  simp [clear,execute,step,live,Cpu.readOperand,Cpu.writeOperand,Cpu.stopped,wellFormed2,
    Operand.isMem,Cpu.writeMem,Cpu.setRip,Ea.addr,Ea.offset,fromReg,Regs.get,Operand.locked,
    BitVec.add_assoc]
  rfl

end Discv5.OnDatagram.X86_64
