import ImportedProofs.Secp256k1PointDouble.RISCV64.Copy
import ImportedProofs.Secp256k1PointDouble.RISCV64.Locals
import Proofs.HMACSHA256.RISCV64Frame

namespace Discv5.Imported.Secp256k1PointDouble.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute copyPrefix)
open Crypto.P256.ModPow.RISCV64 (load store)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.HMACSHA256.ARM64 (writeWords)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def reserve : Op := scalar (.addi 2 2 (-400#64)) 2

def save (slot : FrameSlot) : Op := store slot.register 2 (BitVec.ofNat 64 (288 + 8 * slot.index)) 2

def setup : List Op :=
  [Crypto.P256.ModPow.RISCV64.move 9 10,
    scalar (.auipc 27 4096) 4, scalar (.addi 27 27 (-0x6b6#64)) 4,
    scalar (.auipc 26 4096) 4, scalar (.addi 26 26 (-0x5ae#64)) 4]

def spill : List Op := reserve :: frameSlots.map save

def capture : List Op := copyPrefix 11 2 0 0 4 2 12

theorem entry_shape : entry = (spill ++ setup) ++ capture := by decide +kernel

theorem reserve_stack (s : CPU) : (reserve.step s).reg 2 = s.reg 2 - 400#64 := by
  change ((s.advance 2).put 2 (s.reg 2 + (-400#64))).reg 2 = _
  rw [Crypto.RISCV64.reg_put, BitVec.sub_eq_add_neg]
  rfl

private theorem save_regs (slot : FrameSlot) (s : CPU) (r : Reg) :
    ((save slot).step s).reg r = s.reg r := rfl

theorem execute_cons (head : Op) (tail : List Op) (s : CPU) :
    execute (head :: tail) s = execute tail (head.step s) := rfl

private theorem save_pc (slot : FrameSlot) (s : CPU) : ((save slot).step s).pc = s.pc + 2#64 := rfl

private theorem saves_regs (slots : List FrameSlot) (s : CPU) (r : Reg) :
    (execute (slots.map save) s).reg r = s.reg r := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    exact (ih ((save slot).step s)).trans (save_regs slot s r)

private theorem saves_pc (slots : List FrameSlot) (s : CPU) :
    (execute (slots.map save) s).pc = s.pc + BitVec.ofNat 64 (2 * slots.length) := by
  induction slots generalizing s with
  | nil => change s.pc = s.pc + 0#64; rw [BitVec.add_zero]
  | cons slot tail ih =>
    change (execute (tail.map save) ((save slot).step s)).pc = _
    rw [ih, save_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    simp only [List.length_cons]
    omega

theorem spill_register (s : CPU) (r : Reg) (other : r ≠ 2#5) :
    (execute spill s).reg r = s.reg r := by
  rw [spill, execute_cons, saves_regs]
  change ((s.advance 2).put 2 _).reg r = _
  rw [Crypto.RISCV64.reg_put]
  by_cases zero : r = 0#5
  · subst r; rfl
  · simp [other, zero]

theorem spill_stack (s : CPU) : (execute spill s).reg 2 = s.reg 2 - 400#64 :=
  by
    rw [spill, execute_cons]
    exact (saves_regs frameSlots (reserve.step s) 2).trans (reserve_stack s)

theorem spill_pc (s : CPU) : (execute spill s).pc = s.pc + 28#64 := by
  rw [spill, execute_cons, saves_pc, show (reserve.step s).pc = s.pc + 2#64 from rfl, BitVec.add_assoc]
  change s.pc + 28#64 = s.pc + 28#64
  rfl

structure SetupEffect (s t : CPU) : Prop where
  sp : t.reg 2 = s.reg 2
  source : t.reg 11 = s.reg 11
  output : t.reg 9 = s.reg 10
  modulus : t.reg 27 = s.pc + 0x94c#64
  b3 : t.reg 26 = s.pc + 0xa5c#64
  pc : t.pc = s.pc + 18#64
  memory : t.mem = s.mem

set_option linter.unusedSimpArgs false in
theorem setup_effect (s : CPU) : SetupEffect s (execute setup s) := by
  constructor <;>
    simp (config := {decide := true}) [setup, execute, Crypto.P256.ModPow.RISCV64.move,
      scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      CPU.advance, CPU.reg, CPU.put, Crypto.RISCV64.reg_zero, BitVec.add_assoc]

end Discv5.Imported.Secp256k1PointDouble.RISCV64
