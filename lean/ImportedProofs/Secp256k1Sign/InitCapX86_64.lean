import ImportedProofs.Secp256k1Sign.InitSelectX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

set_option maxRecDepth 36000
set_option maxHeartbeats 3500000

def capOps (src bound dst : Val) : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rbx src)),7⟩,
   ⟨.mov .d (.reg .rcx) (.imm bound),5⟩,
   ⟨.bin .cmp .q (.reg .rax) (.reg .rcx),3⟩,
   ⟨.cmov .a .q .rax (.reg .rcx),4⟩,
   ⟨.mov .q (.mem (fromReg .rdi dst)) (.reg .rax),4⟩]

theorem cap_effect (s : Cpu) (src bound dst v : Val) (live : s.ms = none)
    (read : (byteView s.mem).read64 (s.regs.get .rbx + src) = v)
    (fit : Value.trunc .d bound = bound) :
    let t := execute (capOps src bound dst) s
    t.rip = s.rip + 23 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧
    byteView t.mem = (byteView s.mem).write64 (s.regs.get .rdi + dst) (clamp v bound) ∧
    ∀ r, r ≠ .rax → r ≠ .rcx → t.regs.get r = s.regs.get r := by
  simp only [execute,capOps,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem .q .rax _ live rfl,step_mov_reg_imm .d .rcx _ (by exact live),
    step_cmp_reg_reg .q .rax .rcx (by exact live),cmov_effect (by exact live),
    step_mov_mem_reg .q _ .rax (by exact live) rfl]
  have aboveFlag (f : Flags) : (if Cc.a.eval (Flags.sub .q v bound f) then bound else v) =
      clamp v bound := by simp [above,clamp]
  have df (a b : Val) (f : Flags) : (Flags.sub .q a b f).df = f.df := rfl
  simp (config := {decide := true}) [live,byteView_read64,byteView_write64,Ea.addr,Ea.offset,fromReg,
    Cpu.getReg,Regs.get_set_ne,Regs.get_set_same,Value.writeView,Value.trunc_q,BitVec.add_assoc,
    fit,read,aboveFlag,df]
  intro r hr hd
  simp [Regs.get_set_ne,Ne.symm hr,Ne.symm hd]

end Discv5.Init.X86_64
