import ImportedProofs.Secp256k1PointAffine.RISCV64.Code
import Proofs.P256ModPow.RISCVFrame

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.P256.ModPow.RISCV64 (run move store spill spill_effect)
open Crypto.HMACSHA256.RISCV64 (enteredFrame enteredFrame_sp enteredFrame_pc enteredFrame_reg)
open Crypto.AES128CTR.RISCV64 (aesCall aes_call_effect)

def capture : List Op :=
  [move 9 10, move 18 11, scalar (.auipc 27 0) 4, scalar (.addi 27 27 0x788) 4]

def writeOne : List Op :=
  [scalar (.addi 5 0 1) 2, store 5 2 32 2, store 0 2 40 2, store 0 2 48 2, store 0 2 56 2]

def arguments : List Op :=
  [move 10 2, scalar (.addi 11 18 64) 4, scalar (.auipc 12 4096) 4,
    scalar (.addi 12 12 (-0x740#64)) 4, move 13 27]

theorem entry_split : entry = ((spill ++ capture) ++ writeOne) ++ arguments := rfl

private theorem execute_append (ops tail : List Op) (s : CPU) :
    run (ops ++ tail) s = run tail (run ops s) := List.foldl_append

structure Captured (s t : CPU) : Prop where
  stack : t.reg 2 = s.reg 2
  xy : t.reg 9 = s.reg 10
  point : t.reg 18 = s.reg 11
  table : t.reg 27 = s.pc + 0x78c#64
  pc : t.pc = s.pc + 12#64
  memory : t.mem = s.mem

set_option linter.unusedSimpArgs false in
theorem capture_effect (s : CPU) : Captured s (run capture s) := by
  constructor <;>
    simp (config := {decide := true}) [capture, run, move, scalar, Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      reg_zero, CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

def oneMemory (s : CPU) : Arm64.Memory :=
  (((s.mem.write64 (s.reg 2 + 32#64) 1).write64 (s.reg 2 + 40#64) 0).write64
    (s.reg 2 + 48#64) 0).write64 (s.reg 2 + 56#64) 0

set_option linter.unusedSimpArgs false in
theorem write_one_effect (s : CPU) :
    run writeOne s = {s.put 5 1 with mem := oneMemory s, pc := s.pc + 10#64} := by
  simp (config := {decide := true}) [writeOne, run, store, scalar, Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    reg_zero, CPU.advance, CPU.put, CPU.reg, CPU.write, Crypto.RISCV64.Width.store, oneMemory, BitVec.add_assoc]

structure Arguments (s t : CPU) : Prop where
  stack : t.reg 2 = s.reg 2
  xy : t.reg 9 = s.reg 9
  point : t.reg 18 = s.reg 18
  table : t.reg 27 = s.reg 27
  destination : t.reg 10 = s.reg 2
  z : t.reg 11 = s.reg 18 + 64#64
  exponent : t.reg 12 = s.pc + 0x8c6#64
  modulus : t.reg 13 = s.reg 27
  pc : t.pc = s.pc + 16#64
  memory : t.mem = s.mem

set_option linter.unusedSimpArgs false in
theorem arguments_effect (s : CPU) : Arguments s (run arguments s) := by
  constructor <;>
    simp (config := {decide := true}) [arguments, run, move, scalar, Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      reg_zero, CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

def entryState (s : CPU) : CPU := run entry s

structure Entered (s t : CPU) : Prop where
  pc : t.pc = s.pc + 0x42#64
  stack : t.reg 2 = s.reg 2 - 176#64
  xy : t.reg 9 = s.reg 10
  point : t.reg 18 = s.reg 11
  table : t.reg 27 = s.pc + 0x7a8#64
  destination : t.reg 10 = s.reg 2 - 176#64
  z : t.reg 11 = s.reg 11 + 64#64
  exponent : t.reg 12 = s.pc + 0x8f8#64
  modulus : t.reg 13 = s.pc + 0x7a8#64
  memory : t.mem = (((((enteredFrame .entry s).mem).write64 (s.reg 2 - 176#64 + 32#64) 1).write64
    (s.reg 2 - 176#64 + 40#64) 0).write64 (s.reg 2 - 176#64 + 48#64) 0).write64
    (s.reg 2 - 176#64 + 56#64) 0

private def afterOne (s : CPU) : CPU := {s.put 5 1 with mem := oneMemory s, pc := s.pc + 10#64}

private theorem after_one_reg (s : CPU) (r : Reg) (other : r ≠ 5#5) :
    (afterOne s).reg r = s.reg r := by
  have neq : r.toNat ≠ 5 := by intro h; apply other; apply BitVec.eq_of_toNat_eq; exact h
  simp [afterOne, CPU.reg, CPU.put, Ne.symm neq]

private theorem after_one_pc (s : CPU) : (afterOne s).pc = s.pc + 10#64 := rfl

private theorem after_one_mem (s : CPU) : (afterOne s).mem = oneMemory s := rfl

private theorem one_execution (s : CPU) : run writeOne s = afterOne s := write_one_effect s

attribute [local irreducible] run afterOne

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem entry_effect (s : CPU) : Entered s (entryState s) := by
  unfold entryState
  rw [entry_split, execute_append, execute_append, execute_append, spill_effect, one_execution]
  let framed := enteredFrame .entry s
  let captured := run capture framed
  let written := afterOne captured
  have a := capture_effect framed
  have b : Arguments written (run arguments written) := arguments_effect written
  have sp : framed.reg 2 = s.reg 2 - 176#64 := enteredFrame_sp .entry s
  have pc : framed.pc = s.pc + 28#64 := enteredFrame_pc .entry s
  have capturedStack := a.stack.trans sp
  have x := a.xy.trans (enteredFrame_reg .entry s 10 (by decide))
  have y := a.point.trans (enteredFrame_reg .entry s 11 (by decide))
  have table : captured.reg 27 = s.pc + 0x7a8#64 := by rw [a.table, pc, BitVec.add_assoc]; rfl
  have writtenStack : written.reg 2 = s.reg 2 - 176#64 :=
    (after_one_reg captured 2 (by decide)).trans capturedStack
  have writtenPoint : written.reg 18 = s.reg 11 := (after_one_reg captured 18 (by decide)).trans y
  have writtenTable : written.reg 27 = s.pc + 0x7a8#64 := (after_one_reg captured 27 (by decide)).trans table
  refine ⟨?_, b.stack.trans writtenStack, b.xy.trans ((after_one_reg captured 9 (by decide)).trans x),
    b.point.trans writtenPoint, b.table.trans writtenTable, b.destination.trans writtenStack,
    b.z.trans (congrArg (· + 64#64) writtenPoint), ?_, b.modulus.trans writtenTable, ?_⟩
  · rw [b.pc, after_one_pc, a.pc, pc]
    bv_omega
  · rw [b.exponent, after_one_pc, a.pc, pc]
    bv_omega
  · rw [b.memory, after_one_mem, oneMemory, capturedStack, a.memory]

end Discv5.Imported.Secp256k1PointAffine.RISCV64
