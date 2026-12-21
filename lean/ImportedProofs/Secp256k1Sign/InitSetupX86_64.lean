import ImportedProofs.Secp256k1Sign.InitSelectX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

set_option maxRecDepth 36000
set_option maxHeartbeats 3500000

def setup : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rbx 32)),4⟩,
   ⟨.mov .q (.mem (fromReg .rbp 104)) (.reg .rax),4⟩,
   ⟨.lea .q .rdi (fromReg .rbp 2056),7⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rbx 112)),4⟩,
   ⟨.mov .q (.mem (fromReg .rdi 0)) (.reg .rax),3⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rbx 120)),4⟩,
   ⟨.mov .q (.mem (fromReg .rdi 8)) (.reg .rax),4⟩]

theorem setup_effect (s : Cpu) {c : Config}
    (h : LimitInput (byteView s.mem) (s.regs.get .rbx) (s.regs.get .rbp) c) (live : s.ms = none) :
    let t := execute setup s
    t.rip = s.rip + 30 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧
    byteView t.mem = throughTable (byteView s.mem) (s.regs.get .rbp) c ∧
    t.regs.get .rdi = s.regs.get .rbp + 2056 ∧
    ∀ r, r ≠ .rax → r ≠ .rdi → t.regs.get r = s.regs.get r := by
  simp only [execute,setup,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem .q .rax (fromReg .rbx 32) live rfl,
    step_mov_mem_reg .q (fromReg .rbp 104) .rax (by exact live) rfl,
    step_lea .q .rdi _ (by exact live) rfl,
    step_mov_reg_mem .q .rax (fromReg .rbx 112) (by exact live) rfl,
    step_mov_mem_reg .q (fromReg .rdi 0) .rax (by exact live) rfl,
    step_mov_reg_mem .q .rax (fromReg .rbx 120) (by exact live) rfl,
    step_mov_mem_reg .q (fromReg .rdi 8) .rax (by exact live) rfl]
  have seq := h.config.loaded.seq
  have bucket := h.afterSeq.config.loaded.bucketLimit
  have table := h.afterBucket.config.loaded.tableLimit
  unfold throughBucket throughSeq at table
  unfold throughSeq at bucket
  simp at seq bucket table
  simp (config := {decide := true}) [throughTable,throughBucket,throughSeq,byteView_read64,
    byteView_write64,live,Ea.addr,Ea.offset,fromReg,Cpu.getReg,Regs.get_set_ne,Regs.get_set_same,
    Value.writeView_q,Value.trunc_q,BitVec.add_assoc,seq,bucket,table]
  intro r hr hd
  simp [Regs.get_set_ne,Ne.symm hr,Ne.symm hd]

end Discv5.Init.X86_64
