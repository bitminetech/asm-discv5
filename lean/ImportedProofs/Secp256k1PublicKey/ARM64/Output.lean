import ImportedProofs.Secp256k1PublicKey.ARM64.Publish
import ImportedProofs.Secp256k1PublicKey.Encoding
import ImportedProofs.Secp256k1PublicKey.ARM64.OutputBytes

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (Memory State)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs wordAt)
open Crypto.P256.ModPow.ARM64 (limbs_written)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open EthLib.Base.ByteOrder (toLE)

def compressedAt (m : Memory) (output : BitVec 64) : List UInt8 :=
  UInt8.ofBitVec (m.read8 output) :: List.ofFn (privateBytesAt m (output + 1#64))

private theorem reversed_bytes (m : Memory) (p : BitVec 64) (w : Words) (i : Fin 32) :
    privateBytesAt (writeLimbs m p (reverseWords w)) p i =
      UInt8.ofNat (w.value / 256 ^ (31 - i.val)) := by
  unfold privateBytesAt
  rw [memory_byte, limbs_written, encode_reversed, Vector.getElem_reverse]
  simp only [toLE, Vector.getElem_ofFn, Nat.shiftRight_eq_div_pow]
  congr 2
  rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]

private theorem parity_low (y : Words) : y.value % 2 = y.low.toNat % 2 := by
  simp only [Words.value, Crypto.P256.ModAdd.B, Nat.reducePow]
  omega

private theorem tag_value (y : BitVec 64) :
    UInt8.ofBitVec (((y &&& 1#64) ||| 2#64).setWidth 8) = UInt8.ofNat (2 + y.toNat % 2) := by
  have parity : (y &&& 1#64).toNat = y.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have low : (y &&& 1#64) = 0#64 ∨ (y &&& 1#64) = 1#64 := by
    simp only [← BitVec.toNat_inj, parity, BitVec.reduceToNat]
    omega
  rcases low with zero | one
  · have eq : y.toNat % 2 = 0 := by rw [← parity, zero]; rfl
    rw [zero, eq]
    rfl
  · have eq : y.toNat % 2 = 1 := by rw [← parity, one]; rfl
    rw [one, eq]
    rfl

theorem compressed_written (m : Memory) (output : BitVec 64) (x y : Words) :
    compressedAt
      (writeLimbs (m.write8 output (((y.low &&& 1#64) ||| 2#64).setWidth 8))
        (output + 1#64) (reverseWords x)) output =
      encodeCoordinates x.value y.value := by
  let tag := ((y.low &&& 1#64) ||| 2#64).setWidth 8
  let before := m.write8 output tag
  unfold compressedAt encodeCoordinates
  congr 1
  · have apart : 8 * 4 ≤ (output - (output + 1#64)).toNat := by
      rw [show output - (output + 1#64) = -1#64 by bv_omega]
      decide
    have same := writeWords_outside before (output + 1#64) (wordAt (reverseWords x)) 4 output apart
    change UInt8.ofBitVec ((Crypto.HMACSHA256.ARM64.writeWords before (output + 1#64) (wordAt (reverseWords x)) 4).read8 output) = _
    have readSame : (Crypto.HMACSHA256.ARM64.writeWords before (output + 1#64)
        (wordAt (reverseWords x)) 4).read8 output = before.read8 output := by
      simp only [Arm64.Memory.read8, same]
    rw [readSame]
    change UInt8.ofBitVec ((m.write8 output tag).read8 output) = _
    rw [show (m.write8 output tag).read8 output = tag by simp [Memory.read8, Memory.write8]]
    exact (tag_value y.low).trans (congrArg (fun n => UInt8.ofNat (2 + n)) (parity_low y).symm)
  · apply congrArg List.ofFn
    funext i
    exact reversed_bytes before (output + 1#64) x i

set_option maxHeartbeats 4000000 in
theorem published_bytes (s : State) :
    compressedAt (publishedMemory s) (s.readReg64 .x20) =
      encodeCoordinates (readLimbs s.mem (s.sp + 224#64)).value
        (readLimbs s.mem (s.sp + 256#64)).value :=
  compressed_written s.mem (s.readReg64 .x20)
    (readLimbs s.mem (s.sp + 224#64)) (readLimbs s.mem (s.sp + 256#64))

end Discv5.Imported.Secp256k1PublicKey.ARM64
