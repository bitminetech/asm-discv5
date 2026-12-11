import ImportedProofs.Discv5ReseedRISCV64.UserSHACall

namespace Discv5.Reseed.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def frame (s : CPU) : Addr := s.reg 2 - 208#64

def saveWords (s : CPU) (reg : Reg) (off : Nat) : Memory :=
  s.mem.write64 (s.reg 2 + BitVec.ofNat 64 off) (s.reg reg)

def wordsInstr (location : Reg × Nat) : Instruction :=
  ⟨.store .double location.1 2 (BitVec.ofNat 64 location.2), 2⟩

def wordFold (sp : Addr) (regs : Reg → Addr) (memory : Memory) (location : Reg × Nat) : Memory :=
  memory.write64 (sp + BitVec.ofNat 64 location.2) (regs location.1)

theorem saveWordSequence (s : CPU) (locations : List (Reg × Nat)) :
    run (locations.map wordsInstr) s =
      {s with
        pc := s.pc + BitVec.ofNat 64 (2 * locations.length)
        mem := locations.foldl (wordFold (s.reg 2) s.reg) s.mem} := by
  induction locations generalizing s with
  | nil => simp [run]
  | cons location tail ih =>
    change run (tail.map wordsInstr) ((wordsInstr location).step s) = _
    rw [ih]
    simp [wordFold, wordsInstr, Instruction.step, Width.store, CPU.write, CPU.advance, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc,
      BitVec.add_comm 2#64]
    rfl

theorem registers_after_stack (s : CPU) :
    (s.put 2 (frame s)).reg = fun reg => if reg = 0 then 0 else if reg = 2 then frame s else s.reg reg := by
  funext reg
  exact reg_put _ _ _ _

end Discv5.Reseed.RISCV64
