import ImportedProofs.Secp256k1PublicKey.RISCV64.Front
import ImportedProofs.Secp256k1PointDouble.RISCV64.Restore

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.P256.ModPow.RISCV64 (move)
open Secp256k1PointDouble.RISCV64 (spill spill_stack spill_pc spill_memory spill_register savedMemory restore)
open Crypto.Keccak256 (byteLength)

def holdPointers : List Crypto.X25519.Invert.RISCV64.Op := [move 9 10, move 18 11]

def openFrame : List Crypto.X25519.Invert.RISCV64.Op := spill ++ holdPointers
def closeFrame : List Crypto.X25519.Invert.RISCV64.Op := restore

theorem frame_code :
    (instructions.take 16).mapM decodeChunk = some (openFrame.map Op.core) ∧
    (instructions.drop 242).mapM decodeChunk = some (closeFrame.map Op.core) ∧
    byteLength (instructions.take 242) = 0x338 := by decide +kernel

structure Opened (s t : CPU) : Prop where
  stack : t.reg 2 = s.reg 2 - 400#64
  scalar : t.reg 9 = s.reg 10
  output : t.reg 18 = s.reg 11
  pc : t.pc = s.pc + 32#64
  memory : t.mem = savedMemory s

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
set_option linter.unusedSimpArgs false in
theorem open_effect (s : CPU) : Opened s (execute openFrame s) := by
  have stages : execute openFrame s = execute holdPointers (execute spill s) :=
    List.foldl_append (f := fun s op => Crypto.X25519.Invert.RISCV64.Op.step op s) (l := spill) (l' := holdPointers) (b := s)
  rw [stages]
  let t := execute spill s
  have pc : t.pc = s.pc + 28#64 := spill_pc s
  have sp : t.reg 2 = s.reg 2 - 400#64 := spill_stack s
  have mem : t.mem = savedMemory s := spill_memory s
  have input : t.reg 10 = s.reg 10 := spill_register s 10 (by decide)
  have output : t.reg 11 = s.reg 11 := spill_register s 11 (by decide)
  change Opened s (execute holdPointers t)
  constructor <;>
    simp (config := {decide := true}) [holdPointers, execute, move, Crypto.X25519.Invert.RISCV64.scalar,
      Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, CPU.advance, CPU.reg, CPU.put, Crypto.RISCV64.reg_zero, BitVec.add_assoc, pc, sp, mem, input, output]
  all_goals first | simpa [CPU.reg] using sp | simpa [CPU.reg] using input | simpa [CPU.reg] using output

end Discv5.Imported.Secp256k1PublicKey.RISCV64
