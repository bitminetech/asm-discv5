import ImportedProofs.Secp256k1PublicKey.RISCV64.Code
import ImportedProofs.Secp256k1PointMul.RISCV64.Control

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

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

def mulJump : Op := .core (.core (aesCall 0x1d7c))
def affineJump : Op := .core (.core (aesCall 0x2364))

theorem argument_decoding :
    ((instructions.drop 162).take 3).mapM decodeChunk = some (mulArguments.map Op.core) ∧
    ((instructions.drop 166).take 2).mapM decodeChunk = some (affineArguments.map Op.core) ∧
    byteLength (instructions.take 162) = 0x20e ∧ byteLength (instructions.take 166) = 0x218 := by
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
    CallEffect s (mulJump.step s) (mulBase base) (base + 0x218#64) := by
  have model : mulJump.step s = { s.put 1 (base + 0x218#64) with pc := mulBase base } := by
    change (aesCall (0x1d7c#64)).step s = _
    rw [aes_call_effect, pc]
    simp [mulBase, mulCall, mulOffset, BitVec.add_assoc]
  rw [model]
  constructor <;> simp (config := {decide := true}) [CPU.reg, CPU.put]

set_option linter.unusedSimpArgs false in
theorem affine_branch (base : Addr) (s : CPU) (pc : s.pc = base + BitVec.ofNat 64 affineCall) :
    CallEffect s (affineJump.step s) (affineBase base) (base + 0x220#64) := by
  have model : affineJump.step s = { s.put 1 (base + 0x220#64) with pc := affineBase base } := by
    change (aesCall (0x2364#64)).step s = _
    rw [aes_call_effect, pc]
    simp [affineBase, affineCall, affineOffset, BitVec.add_assoc]
  rw [model]
  constructor <;> simp (config := {decide := true}) [CPU.reg, CPU.put]

theorem mul_source (s : CPU) : (mulJump.step s).reg 12 = s.reg 12 := by
  change ((aesCall (0x1d7c#64)).step s).reg 12 = _
  rw [aes_call_effect]
  simp (config := {decide := true}) [CPU.reg, CPU.put]

end Discv5.Imported.Secp256k1PublicKey.RISCV64
