import ImportedProofs.Secp256k1Sign.InitSelectX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

set_option maxRecDepth 36000
set_option maxHeartbeats 3500000

open Crypto.Poly1305.X86_64 (move)

def lan : List Instr :=
  [⟨.bin .cmp .q (.mem (fromReg .rbx 144)) (.imm 0),8⟩,
   ⟨.setcc .ne (.mem (fromReg .rdi 32)),4⟩,
   move .rdi .rbp,
   ⟨.lea .q .rsi (fromReg .rbx 40),4⟩]

theorem write_byte (m : Mem) (a x : Val) :
    byteView (m.writeSize .b a x) = (byteView m).write8 a (x.extractLsb' 0 8) := by
  simp [Mem.writeSize,Size.bytes,Mem.writeN,Crypto.X86_64.byteView_write,
    BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 64)]

theorem lan_effect (s : Cpu) (v : Val) (live : s.ms = none)
    (read : (byteView s.mem).read64 (s.regs.get .rbx + 144#64) = v) :
    let t := execute lan s
    t.rip = s.rip + 19 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧
    byteView t.mem = (byteView s.mem).write8 (s.regs.get .rdi + 32) ((flag v).extractLsb' 0 8) ∧
    t.regs.get .rdi = s.regs.get .rbp ∧ t.regs.get .rsi = s.regs.get .rbx + 40 ∧
    ∀ r, r ≠ .rdi → r ≠ .rsi → t.regs.get r = s.regs.get r := by
  simp only [execute,lan,move,List.foldl_cons,List.foldl_nil]
  rw [step_cmp_mem_imm .q _ 0 live rfl,step_setcc_mem .ne _ (by exact live) rfl,
    step_mov_reg_reg .q .rdi .rbp (by exact live),step_lea .q .rsi _ (by exact live) rfl]
  have df (a b : Val) (f : Flags) : (Flags.sub .q a b f).df = f.df := rfl
  have one (f : Flags) : (if Cc.ne.eval (Flags.sub .q v 0#64 f) then 1#64 else 0#64) = flag v := by
    rw [show Cc.ne.eval (Flags.sub .q v 0#64 f) = decide (v ≠ 0#64) from nonzero v f,flag]
    by_cases e : v = 0#64 <;> simp [e]
  simp (config := {decide := true}) [live,byteView_read64,write_byte,Ea.addr,Ea.offset,fromReg,
    Cpu.getReg,Regs.get_set_ne,Regs.get_set_same,Value.writeView_q,Value.trunc_q,BitVec.add_assoc,
    read,one,df]
  intro r hr hd
  simp [Regs.get_set_ne,Ne.symm hr,Ne.symm hd]

end Discv5.Init.X86_64
