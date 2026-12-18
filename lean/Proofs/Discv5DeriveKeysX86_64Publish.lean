import Proofs.Discv5DeriveKeysX86_64Metadata
import Proofs.Discv5DeriveKeysStream

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.ChaCha20.X86_64 (execute fromReg)

def publishCode : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 720)), 8⟩,
   ⟨.mov .q (.mem (fromReg .r14 0)) (.reg .rax), 3⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 728)), 8⟩,
   ⟨.mov .q (.mem (fromReg .r14 8)) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 736)), 8⟩,
   ⟨.mov .q (.mem (fromReg .r14 16)) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 744)), 8⟩,
   ⟨.mov .q (.mem (fromReg .r14 24)) (.reg .rax), 4⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩]

set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

structure Published (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 49#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : byteView t.mem = publish (byteView s.mem) (work s) (s.regs.get .r14)
  code : t.regs.get .rax = 0
  live : t.ms = none

set_option linter.unusedSimpArgs false in
theorem publish_effect (s : Cpu) (live : s.ms = none)
    (away : OutputAway (work s) (s.regs.get .r14)) :
    Published s (execute publishCode s) := by
  simp only [publishCode, execute, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_mem .q .rax (fromReg .rsp 720) (by exact live) rfl,
    step_mov_mem_reg .q (fromReg .r14 0) .rax (by exact live) rfl]
  rw [step_mov_reg_mem .q .rax (fromReg .rsp 728) (by exact live) rfl,
    step_mov_mem_reg .q (fromReg .r14 8) .rax (by exact live) rfl]
  rw [step_mov_reg_mem .q .rax (fromReg .rsp 736) (by exact live) rfl,
    step_mov_mem_reg .q (fromReg .r14 16) .rax (by exact live) rfl]
  rw [step_mov_reg_mem .q .rax (fromReg .rsp 744) (by exact live) rfl,
    step_mov_mem_reg .q (fromReg .r14 24) .rax (by exact live) rfl]
  rw [step_xor_reg_reg .d .rax .rax (by exact live)]
  have copy := transfer_eq (byteView s.mem) away
  unfold work at copy
  constructor <;> simp (config := {decide := true}) [Cpu.getReg, Value.writeView, Value.trunc,
    Size.mask, Ea.addr, Ea.offset, fromReg, Regs.get_set_same, Regs.get_set_ne, Regs.set_set_same,
    BitVec.add_assoc, live, byteView_read64, byteView_write64, ← copy, transfer, work]
  simp only [show 18446744073709551615#64 = BitVec.allOnes 64 by rfl, BitVec.and_allOnes]

theorem publish_checked (layout : LinkLayout) : checkPath layout 0x17f publishCode = true := by
  cases layout <;> decide +kernel

end Discv5.DeriveKeys.X86_64
