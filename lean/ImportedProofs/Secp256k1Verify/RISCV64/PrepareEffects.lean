import ImportedProofs.Secp256k1Verify.RISCV64.PrepareCode
import Proofs.X25519Invert.RISCV64Copy

namespace Discv5.Imported.Secp256k1Verify.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar copyPrefix transfer transfer_effect)
open Crypto.HMACSHA256.ARM64 (writeWords)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

theorem radix_copy_definition :
    copyRadixSquare = copyPrefix 25 2 0x48 0x320 4 4 4 := by decide +kernel

theorem coordinates_copy_definition :
    copyGeneratorCoordinates = globalAddress 0x31a ++ copyPrefix 6 2 0 0x60 4 2 8 := by decide +kernel

theorem height_copy_definition :
    copyGeneratorHeight = globalAddress 0x212 ++ copyPrefix 6 2 0x28 0xa0 4 2 4 := by decide +kernel

theorem copy_pc (s : CPU) (src dst : Reg) (fromOff toOff readWidth writeWidth n : Nat)
    (kept : dst ≠ 5#5) :
    (execute (copyPrefix src dst fromOff toOff readWidth writeWidth n) s).pc =
      s.pc + BitVec.ofNat 64 (n * (readWidth + writeWidth)) := by
  induction n with
  | zero => simp [copyPrefix, execute]
  | succ n ih =>
    simp only [copyPrefix, execute, List.foldl_append] at *
    change (execute (transfer src dst (fromOff + 8*n) (toOff + 8*n) readWidth writeWidth)
      (execute (copyPrefix src dst fromOff toOff readWidth writeWidth n) s)).pc = _
    rw [show _ = _ from (transfer_effect
      (execute (copyPrefix src dst fromOff toOff readWidth writeWidth n) s)
      src dst (fromOff + 8*n) (toOff + 8*n) readWidth writeWidth kept).1,
      show (execute (copyPrefix src dst fromOff toOff readWidth writeWidth n) s).pc = _ from ih,
      Nat.succ_mul, BitVec.ofNat_add, BitVec.add_assoc]
    simp only [BitVec.ofNat_add]

structure GlobalAddress (s t : CPU) (disp : Addr) : Prop where
  pc : t.pc = s.pc + 8#64
  memory : t.mem = s.mem
  address : t.reg 6 = s.pc + 0x1000#64 + disp
  saved : ∀ r, r ≠ 6#5 → t.reg r = s.reg r

theorem global_address_effect (s : CPU) (off : Addr) :
    GlobalAddress s (execute (globalAddress off) s) off := by
  constructor
  · change s.pc + 4#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  · rfl
  · simp [globalAddress, execute, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put]
  · intro r away
    by_cases zero : r = 0#5
    · subst r; rfl
    simp [globalAddress, execute, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put, away, zero]

end Discv5.Imported.Secp256k1Verify.RISCV64
