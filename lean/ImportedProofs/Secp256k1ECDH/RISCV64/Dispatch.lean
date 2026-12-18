import ImportedProofs.Secp256k1ECDH.RISCV64.UserSequence
import ImportedProofs.Secp256k1ECDH.RISCV64.Replay

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Memory reg_zero)
open Secp256k1PublicKey.RISCV64 (Op decodeChunk)
open Crypto.X25519.Invert.RISCV64 (scalar)
open Crypto.Keccak256 (byteLength)

def reject : Op := .core (scalar (.branch .ne 10 0 0x2c4#64) 4)

theorem reject_decoded : decodeAt peerBranch = some reject := by decide +kernel

def moveArguments : List Op :=
  [.core (scalar (.add 9 0 11) 2), .core (scalar (.add 18 0 12) 2),
   .core (scalar (.add 11 0 10) 2), .core (scalar (.addi 10 2 32) 2)]

theorem entry_decoded :
    ((instructions.drop 14).take 4).mapM decodeChunk = some moveArguments ∧
    byteLength (instructions.take 14) = 28 := by decide +kernel

theorem lift_arguments (s : CPU) :
    let t := executeWrapper moveArguments s
    t.pc = s.pc + 8#64 ∧ t.reg 10 = s.reg 2 + 32#64 ∧ t.reg 11 = s.reg 10 ∧
    t.reg 9 = s.reg 11 ∧ t.reg 18 = s.reg 12 ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem := by
  simp (config := {decide := true}) [moveArguments, executeWrapper, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

theorem reject_effect (s : CPU) : let t := reject.step s
    t.pc = s.pc + (if s.reg 10 = 0#64 then 4#64 else 0x2c4#64) ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  by_cases accepted : s.reg 10#5 = 0#64 <;>
    simp [reject, scalar, Op.step, Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, Crypto.RISCV64.CPU.advance,
      show s.reg 0#5 = 0#64 from reg_zero s, accepted]

end Discv5.Imported.Secp256k1ECDH.RISCV64
