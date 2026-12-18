import ImportedProofs.Secp256k1ECDH.RISCV64.Arguments
import ImportedProofs.Secp256k1PublicKey.ARM64.Output

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.X25519.Invert.RISCV64 (scalar)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModAdd.ARM64 (writeLimbs)
open Discv5.Imported.Secp256k1PublicKey.ARM64 (compressedAt compressed_written reverseWords)

open Secp256k1PublicKey (encodeCoordinates)
open Secp256k1PublicKey.RISCV64 (Op decodeChunk)

def executeWrapper (ops : List Op) (s : CPU) : CPU := ops.foldl (fun t op => op.step t) s

def storeBE (src : Reg) (off : Nat) : List Op :=
  (List.range 8).flatMap fun i =>
    [.core (scalar (.srli 31 src (BitVec.ofNat 6 (56 - i * 8))) 4),
      .core (scalar (.store .byte 31 18 (BitVec.ofNat 64 (off + i))) 4)]

def writeTag : List Op :=
  [.core (scalar (.load .double 5 2 256) 2),
    .core (scalar (.andi 5 5 1) 4), .orImmediate 5 5 2,
    .core (scalar (.store .byte 5 18 0) 4)]

def readCoordinate : List Op :=
  [.core (scalar (.load .double 14 2 224) 2), .core (scalar (.load .double 15 2 232) 2),
    .core (scalar (.load .double 16 2 240) 2), .core (scalar (.load .double 17 2 248) 2)]

def setOK : Op := .core (scalar (.addi 10 0 0) 2)

def publish : List Op :=
  writeTag ++ readCoordinate ++ storeBE 17 1 ++ storeBE 16 9 ++ storeBE 15 17 ++ storeBE 14 25 ++
    [setOK]

set_option maxRecDepth 20000 in
theorem publish_code :
    ((instructions.drop 145).take 73).mapM decodeChunk = some publish ∧
    byteLength (instructions.take 145) = 0x1d4 ∧ byteLength (instructions.take 218) = 0x2ec := by
  decide +kernel

private theorem reverse_byte (w : Addr) (i : Nat) (fit : i < 8) :
    BitVec.setWidth 8 (w >>> (56 - i * 8)) = (Arm64.rev64 w).extractLsb' (i * 8) 8 := by
  rw [BitVec.setWidth_ushiftRight_eq_extractLsb]
  interval_cases i <;> apply BitVec.eq_of_getLsbD_eq <;> intro k bit
  all_goals interval_cases k
  all_goals
    simp only [Arm64.rev64]
    repeat' first | rw [BitVec.getLsbD_extractLsb'] | rw [BitVec.getLsbD_append]
    rfl

private theorem reverse_last (w : Addr) :
    BitVec.setWidth 8 w = (Arm64.rev64 w).extractLsb' 56 8 := by
  exact reverse_byte w 7 (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 9000000 in
set_option linter.unusedSimpArgs false in
theorem store_be_effect (s : CPU) (src : Reg) (srcValid : src = 14 ∨ src = 15 ∨ src = 16 ∨ src = 17) (off : Nat) :
    executeWrapper (storeBE src off) s =
      { (s.advance 64).put 31 (s.reg src) with
          mem := s.mem.write64 (s.reg 18 + BitVec.ofNat 64 off) (Arm64.rev64 (s.reg src)) } := by
  rcases srcValid with rfl | rfl | rfl | rfl <;>
  simp (config := {decide := true}) [storeBE, List.range, List.range.loop, executeWrapper, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store,
    CPU.advance, CPU.put, CPU.reg, CPU.write, BitVec.ofNat_add, BitVec.add_assoc, Vector.getElem_set,
    Arm64.Memory.write64, Arm64.Memory.writeBytes,
    reverse_byte _ 0 (by decide), reverse_byte _ 1 (by decide), reverse_byte _ 2 (by decide),
    reverse_byte _ 3 (by decide), reverse_byte _ 4 (by decide), reverse_byte _ 5 (by decide),
    reverse_byte _ 6 (by decide)]
  all_goals simp only [reverse_last]

def taggedMemory (s : CPU) : Arm64.Memory :=
  s.mem.write8 (s.reg 18) (((s.mem.read64 (s.reg 2 + 256#64) &&& 1#64) ||| 2#64).setWidth 8)

def tag (s : CPU) : CPU :=
  { (s.advance 14).put 5 ((s.mem.read64 (s.reg 2 + 256#64) &&& 1#64) ||| 2#64) with
      mem := taggedMemory s }

set_option linter.unusedSimpArgs false in
theorem tag_effect (s : CPU) : executeWrapper writeTag s = tag s := by
  simp (config := {decide := true}) [writeTag, tag, taggedMemory, executeWrapper, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store,
    CPU.advance, CPU.put, CPU.reg, CPU.write, Vector.getElem_set, Vector.set_set, BitVec.add_assoc]

private def coordinate (s : CPU) : Words := readLimbs s.mem (s.reg 2 + 224#64)

def loadedCoordinate (s : CPU) : CPU :=
  let w := coordinate s
  ((((s.advance 8).put 14 w.low).put 15 w.midLow).put 16 w.midHigh).put 17 w.high

set_option linter.unusedSimpArgs false in
theorem coordinate_effect (s : CPU) : executeWrapper readCoordinate s = loadedCoordinate s := by
  simp (config := {decide := true}) [readCoordinate, loadedCoordinate, coordinate, readLimbs,
    executeWrapper, Op.step, scalar, Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
    CPU.advance, CPU.put, CPU.reg, Vector.getElem_set, BitVec.add_assoc]

def published (s : CPU) : CPU := executeWrapper publish s

structure Published (s t : CPU) : Prop where
  pc : t.pc = s.pc + 280#64
  stack : t.reg 2 = s.reg 2
  output : t.reg 18 = s.reg 18
  status : t.reg 10 = 0#64
  memory : t.mem = writeLimbs (taggedMemory s) (s.reg 18 + 1#64) (reverseWords (coordinate (tag s)))

set_option maxRecDepth 15000 in
set_option maxHeartbeats 12000000 in
set_option linter.unusedSimpArgs false in
theorem publish_effect (s : CPU) : Published s (published s) := by
  simp only [published, publish, executeWrapper, List.foldl_append]
  change Published s (setOK.step (executeWrapper (storeBE 14 25) (executeWrapper (storeBE 15 17)
    (executeWrapper (storeBE 16 9) (executeWrapper (storeBE 17 1) (executeWrapper readCoordinate
      (executeWrapper writeTag s)))))))
  rw [tag_effect, coordinate_effect, store_be_effect _ _ (by decide),
    store_be_effect _ _ (by decide),
    store_be_effect _ _ (by decide),
    store_be_effect _ _ (by decide)]
  constructor <;> simp (config := {decide := true}) [setOK, Op.step, scalar, loadedCoordinate, tag,
    coordinate, readLimbs, writeLimbs, reverseWords, Crypto.HMACSHA256.ARM64.writeWords,
    Crypto.P256.ModAdd.ARM64.wordAt, Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put,
    CPU.reg, Vector.getElem_set, BitVec.add_assoc]

theorem published_bytes (s : CPU)
    (valid : (⟨s.reg 2 + 224#64, 32⟩ : Crypto.Baseline.Region).Valid)
    (disjointTag : ¬ (⟨s.reg 2 + 224#64, 32⟩ : Crypto.Baseline.Region).Contains (s.reg 18)) :
    compressedAt (published s).mem (s.reg 18) =
      encodeCoordinates (readLimbs s.mem (s.reg 2 + 224#64)).value
        (readLimbs s.mem (s.reg 2 + 256#64)).value := by
  have eql := Discv5.Imported.Secp256k1PointAdd.ARM64.read_limbs_eq
    (m := taggedMemory s) (n := s.mem) (⟨s.reg 2 + 224#64, 32⟩ : Crypto.Baseline.Region)
    valid 0 (by change 0 + 32 ≤ 32; decide) (fun p hp => by
      have diff : p ≠ s.reg 18 := fun eq => disjointTag (eq ▸ hp)
      change p ≠ s.reg 18#5 at diff
      simp [taggedMemory, Arm64.Memory.write8, diff])
  have keeps : coordinate (tag s) = coordinate s := by
    change readLimbs (taggedMemory s) ((tag s).reg 2 + 224#64) = _
    rw [show (tag s).reg 2 = s.reg 2 by simp [tag, CPU.advance, CPU.put, CPU.reg]]
    simpa [coordinate] using eql
  rw [(publish_effect s).memory, keeps]
  exact compressed_written s.mem (s.reg 18) (coordinate s) (readLimbs s.mem (s.reg 2 + 256#64))

end Discv5.Imported.Secp256k1ECDH.RISCV64
