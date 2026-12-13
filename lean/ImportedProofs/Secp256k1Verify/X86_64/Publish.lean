import ImportedProofs.Secp256k1Verify.X86_64.Replay
import Proofs.P256ModMul.X86ABI

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (q_trunc)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModMul.X86_64 (writeLimbs)

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

def clearResult : Instr := ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩
def publish : List Instr :=
  [⟨.mov .q (.mem {base := some .rbx}) (.reg .rbp), 3⟩,
    ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩]

def storeWord (reg : GPR) (offset : Val) (width : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rsp, disp := offset}) (.reg reg), width⟩

theorem store_step (s : Cpu) (reg : GPR) (offset : Val) (width : Nat) (live : s.ms = none) :
    step (storeWord reg offset width) s =
      { s with mem := s.mem.writeSize .q (s.regs.get .rsp + offset) (s.regs.get reg),
               rip := s.rip + BitVec.ofNat 64 width } := by
  simp [storeWord, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.getReg, Ea.addr, Ea.offset]

def storeScalar (offset : Val) : List Instr :=
  [storeWord .r8 offset 8, storeWord .r9 (offset + 8#64) 8,
    storeWord .r10 (offset + 16#64) 8, storeWord .r11 (offset + 24#64) 8]

theorem clear_site : checkPath 0x39 [clearResult] = true := by decide +kernel
theorem publish_site : checkPath 0x453 publish = true := by decide +kernel
theorem store_scalar_sites :
    checkPath 0x89 (storeScalar 0x220) = true ∧
    checkPath 0xff (storeScalar 0x240) = true ∧
    checkPath 0x166 (storeScalar 0x260) = true := by decide +kernel

private def scalarWords (s : Cpu) : Words :=
  ⟨s.regs.get .r8, s.regs.get .r9, s.regs.get .r10, s.regs.get .r11⟩

structure StoredScalar (offset : Val) (s t : Cpu) : Prop where
  memory : t.mem = writeLimbs s.mem (s.regs.get .rsp + offset) (scalarWords s)
  registers : t.regs = s.regs
  flags : t.flags = s.flags
  pc : t.rip = s.rip + 32#64
  live : t.ms = s.ms

theorem store_scalar_effect (s : Cpu) (off : Val) (live : s.ms = none) :
    StoredScalar off s (execute (storeScalar off) s) := by
  constructor <;> simp [storeScalar, execute, store_step, live, writeLimbs, scalarWords, BitVec.add_assoc]

structure Published (s t : Cpu) : Prop where
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rbx) (s.regs.get .rbp)
  registers : t.regs = s.regs.set .rax 0
  flags : t.flags = s.flags
  pc : t.rip = s.rip + 8#64
  live : t.ms = none

set_option linter.unusedSimpArgs false in
theorem publish_effect (s : Cpu) (live : s.ms = none) : Published s (execute publish s) := by
  change Published s (step ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩ (step publish.head! s))
  have first : step publish.head! s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rbx) (s.regs.get .rbp)
      rip := s.rip + 3#64} := by
    simp only [publish, List.head!]
    rw [step_mov_mem_reg .q _ .rbp live rfl]
    simp [Cpu.getReg, Ea.addr, Ea.offset]
  have ready : (step publish.head! s).ms = none := by rw [first]; exact live
  rw [step_mov_reg_imm .d .rax 0#64 ready, first]
  constructor <;> simp [Cpu.setRip, Cpu.setReg, Value.writeView, Value.trunc, Size.mask, BitVec.add_assoc, live]


set_option linter.unusedSimpArgs false in
theorem clear_effect (s : Cpu) (live : s.ms = none) :
    let t := step clearResult s
    t.regs = s.regs.set .rbp 0 ∧ t.mem = s.mem ∧ t.rip = s.rip + 2#64 ∧ t.ms = none := by
  rw [clearResult, step_xor_reg_op .d .rbp false (.reg .rbp) live rfl]
  simp [Cpu.readOperand, Cpu.getReg, Value.writeView, Value.trunc, Size.mask, BitVec.xor_self, live]

end Discv5.Imported.Secp256k1Verify.X86_64
