import ImportedProofs.Secp256k1Decompress.ARM64.Publish
import ImportedProofs.Secp256k1Decompress.Reference
import Proofs.ARM64.ImportedPaddingFinish
import Proofs.P256ModPow.WordBits

namespace Discv5.Imported.Secp256k1Decompress.ARM64

open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (wordAt writeLimbs)
open Crypto.P256.ModPow (limbAt exponent_bit)
open Crypto.HMACSHA256.ARM64 (writeWords_byte)
open Crypto.ARM64.Imported (rev64_byte)

private theorem reversed_word (words : Words) (i : Nat) (bound : i < 4) :
    wordAt (reversed words) i = Arm64.rev64 (limbAt words (3 - i)) := by
  interval_cases i <;> rfl

theorem written_coordinate_byte (m : Arm64.Memory) (base : BitVec 64) (words : Words)
    (i : Fin 32) :
    (writeLimbs m base (reversed words)).read8 (base + BitVec.ofNat 64 i.val) =
      BitVec.ofNat 8 (words.value >>> (8 * (31 - i.val))) := by
  have bound := i.isLt
  let octet : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
  have block : i.val / 8 < 4 := by omega
  have wrote := writeWords_byte m base (wordAt (reversed words)) 4 (i.val / 8) octet block (by decide)
  have address : 8 * (i.val / 8) + octet.val = i.val := by dsimp [octet]; omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, address, reversed_word words _ block, rev64_byte] at wrote
  unfold writeLimbs
  rw [wrote]
  apply BitVec.eq_of_getLsbD_eq
  intro bit bitBound
  let position : Fin 256 := ⟨8 * (31 - i.val) + bit, by omega⟩
  have word := exponent_bit words position
  have limbIndex : position.val / 64 = 3 - i.val / 8 := by dsimp [position]; omega
  have bitIndex : position.val % 64 = 8 * (7 - octet.val) + bit := by
    dsimp [position, octet]
    omega
  rw [limbIndex, bitIndex] at word
  simpa only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, bitBound, decide_true, Bool.true_and,
    Nat.testBit_shiftRight, position, Nat.add_comm bit] using word

end Discv5.Imported.Secp256k1Decompress.ARM64
