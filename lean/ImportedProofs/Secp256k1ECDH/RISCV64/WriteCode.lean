import ImportedProofs.Secp256k1ECDH.RISCV64.Restore

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations)
open Crypto.Keccak256 (byteLength)
open Secp256k1PublicKey.RISCV64 (decodeChunk)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def beforeTag : List Op :=
  [scalar (.load .double 5 2 256) 2, scalar (.andi 5 5 1) 4]

def orTag := Secp256k1PublicKey.RISCV64.Op.orImmediate 5 5 2

def storeOffsets (src : Reg) (off : Nat) :=
  (List.range 8).map fun j => (src, 56 - j * 8, off + j)

def storeList :=
  storeOffsets 17 1 ++ storeOffsets 16 9 ++ storeOffsets 15 17 ++ storeOffsets 14 25

def storeOps (items : List (Reg × Nat × Nat)) : List Op :=
  items.flatMap fun item =>
    [scalar (.srli 31 item.1 (BitVec.ofNat 6 item.2.1)) 4,
     scalar (.store .byte 31 18 (BitVec.ofNat 64 item.2.2)) 4]

def afterTag : List Op :=
  [scalar (.store .byte 5 18 0) 4, scalar (.load .double 14 2 224) 2,
    scalar (.load .double 15 2 232) 2, scalar (.load .double 16 2 240) 2,
    scalar (.load .double 17 2 248) 2] ++ storeOps storeList ++ [scalar (.addi 10 0 0) 2]

def beforeBytes := (instructions.drop 145).take 2
def afterBytes := (instructions.drop 148).take 70

theorem tag_decoded : decodeChunk instructions[147]! = some orTag ∧
    byteLength (instructions.take 147) = 0x1da ∧ byteLength (instructions.take 148) = 0x1de ∧
    publish = beforeTag.map Secp256k1PublicKey.RISCV64.Op.core ++
      [orTag] ++ afterTag.map Secp256k1PublicKey.RISCV64.Op.core := by decide +kernel

theorem before_checked (base : Addr) :
    checkFragment (part (base + 0x1d4#64) beforeBytes) () 0 beforeTag = true := by
  change checkFragment (part 0 beforeBytes) () 0 beforeTag = true
  decide +kernel

theorem after_checked (base : Addr) :
    checkFragment (part (base + 0x1de#64) afterBytes) () 0 afterTag = true := by
  change checkFragment (part 0 afterBytes) () 0 afterTag = true
  decide +kernel

def tagSite (s : CPU) := execute beforeTag s
def afterSite (s : CPU) := orTag.step (tagSite s)

private theorem core_exec (ops : List Op) (s : CPU) :
    executeWrapper (ops.map Secp256k1PublicKey.RISCV64.Op.core) s = execute ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih => exact ih (op.step s)

theorem publish_decomposition (s : CPU) : published s = execute afterTag (afterSite s) := by
  rw [published, tag_decoded.2.2.2]
  simp only [executeWrapper, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact (core_exec afterTag _).trans
    (congrArg (fun t => execute afterTag (orTag.step t)) (core_exec beforeTag s))

theorem tag_sites (s : CPU) :
    (tagSite s).pc = s.pc + 6#64 ∧ (tagSite s).mem = s.mem ∧
    (afterSite s).pc = s.pc + 10#64 ∧ (afterSite s).mem = s.mem ∧
    (afterSite s).reg 2 = s.reg 2 ∧ (afterSite s).reg 18 = s.reg 18 := by
  simp (config := {decide := true}) [tagSite, afterSite, beforeTag, orTag, execute,
    Secp256k1PublicKey.RISCV64.Op.step, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.advance,
    CPU.put, CPU.reg, BitVec.add_assoc]

end Discv5.Imported.Secp256k1ECDH.RISCV64
