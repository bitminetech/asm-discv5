import ImportedProofs.Secp256k1ECDH.RISCV64.Product

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Replay checkFragment fragment_replay)
open Crypto.X25519.Invert.RISCV64 (Op DataGrants observations execute scalar)
open Crypto.AES128CTR.RISCV64 (aesCall aes_call_effect)

def affineOps : List Op := affineArguments ++ [.core (aesCall 0x1de0)]
def affineBytes := (instructions.drop 142).take 3
def affineSite (s : CPU) := execute affineArguments s
def affineEntry (s : CPU) := affineJump.step (affineSite s)

structure AffineCall (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = affineBase base
  link : t.reg 1 = base + 0x1d4#64
  stack : t.reg 2 = s.reg 2
  dest : t.reg 18 = s.reg 18
  source : t.reg 11 = s.reg 2 + 128#64
  output : t.reg 10 = s.reg 2 + 224#64
  memory : t.mem = s.mem

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

theorem affine_checked (base : Addr) :
    checkFragment (part (base + 0x1cc#64) affineBytes) () 0 affineOps = true := by
  change checkFragment (part 0 affineBytes) () 0 affineOps = true
  decide +kernel

set_option linter.unusedSimpArgs false in
theorem affine_setup {base : Addr} {s : CPU} (pc : s.pc = base + 0x1cc#64)
    (text : Text base instructions s) :
    Replay (part (base + 0x1cc#64) affineBytes) s (observations affineOps s) (affineEntry s) ∧
      (observations affineOps s).length = 3 ∧ AffineCall base s (affineEntry s) := by
  have code := text.slice 142 3 0x1cc argument_decoding.2.2.2 (by decide)
  have grants : DataGrants affineOps s := by repeat' constructor
  have path := fragment_replay (affine_checked base) (s := s)
    (by rw [pc]; exact (BitVec.add_zero _).symm) code.loaded code.executable grants
  have ready : (affineSite s).pc = s.pc + 4#64 ∧ (affineSite s).reg 2 = s.reg 2 ∧
      (affineSite s).reg 18 = s.reg 18 ∧ (affineSite s).reg 11 = s.reg 2 + 128#64 ∧
      (affineSite s).reg 10 = s.reg 2 + 224#64 ∧ (affineSite s).mem = s.mem := by
    simp (config := {decide := true}) [affineSite, affineArguments, execute, scalar, Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put,
      CPU.reg, BitVec.add_assoc]
  obtain ⟨site, sp, dest, source, result, memory⟩ := ready
  have target : (affineSite s).pc = base + BitVec.ofNat 64 affineCall := by
    rw [site, pc, BitVec.add_assoc]; rfl
  have jump := affine_branch _ _ target
  have kept : (affineJump.step (affineSite s)).reg 18 = (affineSite s).reg 18 := by
    change ((aesCall 0x1de0).step _).reg 18 = _
    rw [aes_call_effect]
    simp (config := {decide := true}) [CPU.reg, CPU.put]
  exact ⟨path, rfl, jump.pc, jump.link, jump.stack.trans sp, kept.trans dest,
    jump.input.trans source, jump.result.trans result, jump.memory.trans memory⟩

end Discv5.Imported.Secp256k1ECDH.RISCV64
