import ImportedProofs.Secp256k1ECDH.RISCV64.Reject

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Replay checkFragment fragment_replay)
open Crypto.X25519.Invert.RISCV64 (Op DataGrants observations execute scalar)
open Crypto.AES128CTR.RISCV64 (aesCall aes_call_effect)

def setupOps : List Op := capture ++ mulArguments ++ [.core (aesCall 0x17f8)]
def setupBytes := (instructions.drop 134).take 8
def mulSite (s : CPU) := execute mulArguments (execute capture s)
def mulEntry (s : CPU) := mulJump.step (mulSite s)

structure MulCall (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = mulBase base
  link : t.reg 1 = base + 0x1cc#64
  stack : t.reg 2 = s.reg 2
  dest : t.reg 18 = s.reg 18
  source : t.reg 12 = s.reg 2 + 32#64
  scalar : t.reg 11 = s.reg 2
  output : t.reg 10 = s.reg 2 + 128#64
  memory : t.mem = capturedMemory s

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

theorem setup_checked (base : Addr) :
    checkFragment (part (base + 0x1ba#64) setupBytes) () 0 setupOps = true := by
  change checkFragment (part 0 setupBytes) () 0 setupOps = true
  decide +kernel

set_option linter.unusedSimpArgs false in
private theorem site_ready (s : CPU) :
    let t := mulSite s
    t.pc = s.pc + 14#64 ∧ t.reg 2 = s.reg 2 ∧ t.reg 18 = s.reg 18 ∧
    t.reg 12 = s.reg 2 + 32#64 ∧ t.reg 11 = s.reg 2 ∧
    t.reg 10 = s.reg 2 + 128#64 ∧ t.mem = capturedMemory s := by
  simp only [mulSite, capture_effect]
  simp (config := {decide := true}) [mulArguments, Crypto.P256.ModPow.RISCV64.move,
    execute, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put,
    CPU.reg, BitVec.add_assoc]

private theorem mul_dest (s : CPU) : (mulJump.step s).reg 18 = s.reg 18 := by
  change ((aesCall 0x17f8).step s).reg 18 = _
  rw [aes_call_effect]
  simp (config := {decide := true}) [CPU.reg, CPU.put]

theorem prepare_replay {base : Addr} {s : CPU} (pc : s.pc = base + 0x1ba#64)
    (text : Text base instructions s) (grants : DataGrants setupOps s) :
    Replay (part (base + 0x1ba#64) setupBytes) s (observations setupOps s) (mulEntry s) ∧
      (observations setupOps s).length = 8 ∧ MulCall base s (mulEntry s) := by
  have code := text.slice 134 8 0x1ba capture_code.2 (by decide)
  have path := fragment_replay (setup_checked base) (s := s)
    (by rw [pc]; exact (BitVec.add_zero _).symm) code.loaded code.executable grants
  obtain ⟨site, sp, dest, source, key, point, memory⟩ := site_ready s
  have target : (mulSite s).pc = base + BitVec.ofNat 64 mulCall := by
    rw [site, pc, BitVec.add_assoc]; rfl
  have jump := mul_branch _ _ target
  exact ⟨path, rfl, jump.pc, jump.link, jump.stack.trans sp, (mul_dest _).trans dest,
    (mul_source _).trans source, jump.input.trans key, jump.result.trans point, jump.memory.trans memory⟩

end Discv5.Imported.Secp256k1ECDH.RISCV64
