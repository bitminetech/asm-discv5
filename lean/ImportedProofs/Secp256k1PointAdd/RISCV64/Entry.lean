import ImportedProofs.Secp256k1PointAdd.RISCV64.Copy
import ImportedProofs.Secp256k1PointAdd.RISCV64.Locals
import Proofs.HMACSHA256.RISCV64Frame

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute copyPrefix)
open Crypto.P256.ModPow.RISCV64 (load store)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.HMACSHA256.ARM64 (writeWords)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def reserve : Op := scalar (.addi 2 2 (-560#64)) 4

def spillWidth (slot : FrameSlot) : Nat := if slot.index < 8 then 2 else 4

def save (slot : FrameSlot) : Op :=
  store slot.register 2 (BitVec.ofNat 64 (448 + 8 * slot.index)) (spillWidth slot)

def setup : List Op :=
  [Crypto.P256.ModPow.RISCV64.move 9 10,
    scalar (.auipc 27 4096) 4, scalar (.addi 27 27 (-0x3f2#64)) 4,
    scalar (.auipc 26 4096) 4, scalar (.addi 26 26 (-0x2ea#64)) 4]

def spill : List Op := reserve :: frameSlots.map save

def captureSide (input : Input) : List Op := copyPrefix input.register 2 0 input.offset 4 2 12

def capture : List Op := captureSide .first ++ captureSide .second

theorem entry_shape : entry = (spill ++ setup) ++ capture := by decide +kernel

theorem reserve_stack (s : CPU) : (reserve.step s).reg 2 = s.reg 2 - 560#64 := by
  change ((s.advance 4).put 2 (s.reg 2 + (-560#64))).reg 2 = _
  rw [Crypto.RISCV64.reg_put, BitVec.sub_eq_add_neg]
  rfl

private theorem save_regs (slot : FrameSlot) (s : CPU) (r : Reg) :
    ((save slot).step s).reg r = s.reg r := rfl

theorem execute_cons (head : Op) (tail : List Op) (s : CPU) :
    execute (head :: tail) s = execute tail (head.step s) := rfl

private theorem save_pc (slot : FrameSlot) (s : CPU) : ((save slot).step s).pc = s.pc + BitVec.ofNat 64 (spillWidth slot) := rfl

private theorem saves_regs (slots : List FrameSlot) (s : CPU) (r : Reg) :
    (execute (slots.map save) s).reg r = s.reg r := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    exact (ih ((save slot).step s)).trans (save_regs slot s r)

private theorem saves_pc (slots : List FrameSlot) (s : CPU) :
    (execute (slots.map save) s).pc = s.pc + BitVec.ofNat 64 ((slots.map spillWidth).sum) := by
  induction slots generalizing s with
  | nil => change s.pc = s.pc + 0#64; rw [BitVec.add_zero]
  | cons slot tail ih =>
    change (execute (tail.map save) ((save slot).step s)).pc = _
    rw [ih, save_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2

theorem spill_register (s : CPU) (r : Reg) (other : r ≠ 2#5) :
    (execute spill s).reg r = s.reg r := by
  rw [spill, execute_cons, saves_regs]
  change ((s.advance 4).put 2 _).reg r = _
  rw [Crypto.RISCV64.reg_put]
  by_cases zero : r = 0#5
  · subst r; rfl
  · simp [other, zero]

theorem spill_stack (s : CPU) : (execute spill s).reg 2 = s.reg 2 - 560#64 :=
  by
    rw [spill, execute_cons]
    exact (saves_regs frameSlots (reserve.step s) 2).trans (reserve_stack s)

theorem spill_pc (s : CPU) : (execute spill s).pc = s.pc + 40#64 := by
  rw [spill, execute_cons, saves_pc, show (reserve.step s).pc = s.pc + 4#64 from rfl, BitVec.add_assoc]
  change s.pc + 40#64 = s.pc + 40#64
  rfl

structure SetupEffect (s t : CPU) : Prop where
  sp : t.reg 2 = s.reg 2
  source : t.reg 11 = s.reg 11
  source₂ : t.reg 12 = s.reg 12
  output : t.reg 9 = s.reg 10
  modulus : t.reg 27 = s.pc + 0xc10#64
  b3 : t.reg 26 = s.pc + 0xd20#64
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

end Discv5.Imported.Secp256k1PointAdd.RISCV64
