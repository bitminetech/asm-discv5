import ImportedProofs.Secp256k1Sign.InitOpenX86_64
import ImportedProofs.Secp256k1Sign.InitFields
import ImportedProofs.Secp256k1Sign.RecordPublishArgsX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

set_option maxRecDepth 36000
set_option maxHeartbeats 5000000

theorem clock_effect (s : Cpu) {c : Config}
    (h : LoadedConfig (byteView s.mem) (s.regs.get .rbx) c) (live : s.ms = none) :
    let t := execute timers s
    t.rip = s.rip + 24 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧
    byteView t.mem = clockStores (byteView s.mem) (s.regs.get .rbp) c ∧
    ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r := by
  simp only [execute,timers,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem .q .rax _ live rfl,step_mov_mem_reg .q (fromReg .rbp 152) .rax (by exact live) rfl,
    step_add_reg_op .q .rax false (.imm 1000) (by exact live) rfl,
    step_mov_mem_reg .q _ .rax (by exact live) rfl]
  have now : (byteView s.mem).read64 (s.regs.get .rbx + 72#64) = c.now.toBitVec := h.now
  simp (config := {decide := true}) [clockStores,byteView_read64,byteView_write64,live,
    Ea.addr,Ea.offset,fromReg,Cpu.getReg,Cpu.readOperand,Regs.get_set_ne,Regs.get_set_same,
    Value.writeView_q,Value.trunc_q,Flags.addResult,Flags.add,BitVec.add_assoc]
  rw [now]
  refine ⟨rfl,rfl,?_⟩
  intro r hr
  simp [Regs.get_set_ne,Ne.symm hr]

end Discv5.Init.X86_64
