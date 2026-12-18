import ImportedProofs.Secp256k1ECDH.RISCV64.Code
import ImportedProofs.Secp256k1PointMul.RISCV64.Control

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Secp256k1PublicKey.RISCV64 (Op decodeChunk)
open Crypto.RISCV64 (Addr CPU)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModPow.RISCV64 (move)
open Crypto.X25519.Invert.RISCV64 (scalar execute)
open Crypto.AES128CTR.RISCV64 (aesCall aes_call_effect)

def mulBase (base : Addr) : Addr := base + BitVec.ofNat 64 mulOffset
def affineBase (base : Addr) : Addr := base + BitVec.ofNat 64 affineOffset

def mulArguments : List Crypto.X25519.Invert.RISCV64.Op :=
  [scalar (.addi 10 2 128) 2, move 11 2, scalar (.addi 12 2 32) 2]
def affineArguments : List Crypto.X25519.Invert.RISCV64.Op :=
  [scalar (.addi 10 2 224) 2, scalar (.addi 11 2 128) 2]

def mulJump : Op := .core (.core (aesCall 0x17f8))
def affineJump : Op := .core (.core (aesCall 0x1de0))

theorem argument_decoding :
    ((instructions.drop 138).take 3).mapM decodeChunk = some (mulArguments.map Op.core) ∧
    ((instructions.drop 142).take 2).mapM decodeChunk = some (affineArguments.map Op.core) ∧
    byteLength (instructions.take 138) = 0x1c2 ∧ byteLength (instructions.take 142) = 0x1cc := by
  decide +kernel

theorem call_decoding : decodeAt mulCall = some mulJump ∧ decodeAt affineCall = some affineJump := by
  decide +kernel

structure CallEffect (s t : CPU) (target link : Addr) : Prop where
  pc : t.pc = target
  link : t.reg 1 = link
  stack : t.reg 2 = s.reg 2
  memory : t.mem = s.mem
  result : t.reg 10 = s.reg 10
  input : t.reg 11 = s.reg 11

set_option linter.unusedSimpArgs false in
theorem mul_branch (base : Addr) (s : CPU) (pc : s.pc = base + BitVec.ofNat 64 mulCall) :
    CallEffect s (mulJump.step s) (mulBase base) (base + 0x1cc#64) := by
  have model : mulJump.step s = { s.put 1 (base + 0x1cc#64) with pc := mulBase base } := by
    change (aesCall (0x17f8#64)).step s = _
    rw [aes_call_effect, pc]
    simp [mulBase, mulCall, mulOffset, BitVec.add_assoc]
  rw [model]
  constructor <;> simp (config := {decide := true}) [CPU.reg, CPU.put]

set_option linter.unusedSimpArgs false in
theorem affine_branch (base : Addr) (s : CPU) (pc : s.pc = base + BitVec.ofNat 64 affineCall) :
    CallEffect s (affineJump.step s) (affineBase base) (base + 0x1d4#64) := by
  have model : affineJump.step s = { s.put 1 (base + 0x1d4#64) with pc := affineBase base } := by
    change (aesCall (0x1de0#64)).step s = _
    rw [aes_call_effect, pc]
    simp [affineBase, affineCall, affineOffset, BitVec.add_assoc]
  rw [model]
  constructor <;> simp (config := {decide := true}) [CPU.reg, CPU.put]

theorem mul_source (s : CPU) : (mulJump.step s).reg 12 = s.reg 12 := by
  change ((aesCall (0x17f8#64)).step s).reg 12 = _
  rw [aes_call_effect]
  simp (config := {decide := true}) [CPU.reg, CPU.put]

open Crypto.HMACSHA256.ARM64 (writeWords)

def capture : List Crypto.X25519.Invert.RISCV64.Op :=
  [scalar (.store .double 14 2 0) 2, scalar (.store .double 15 2 8) 2,
   scalar (.store .double 16 2 16) 2, scalar (.store .double 17 2 24) 2]

theorem capture_code :
    ((instructions.drop 134).take 4).mapM decodeChunk = some (capture.map Op.core) ∧
    byteLength (instructions.take 134) = 0x1ba := by decide +kernel

def captureWords (s : CPU) (i : Nat) : Addr := (#[s.reg 14, s.reg 15, s.reg 16, s.reg 17])[i]!

def capturedMemory (s : CPU) := writeWords s.mem (s.reg 2) (captureWords s) 4

set_option linter.unusedSimpArgs false in
theorem capture_effect (s : CPU) :
    execute capture s = { s with pc := s.pc + 8#64, mem := capturedMemory s } := by
  simp (config := {decide := true}) [capture, capturedMemory, captureWords, writeWords, execute, scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store,
    CPU.write, CPU.advance, CPU.reg, BitVec.add_assoc]

end Discv5.Imported.Secp256k1ECDH.RISCV64
