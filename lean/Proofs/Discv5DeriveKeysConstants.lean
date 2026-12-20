import Proofs.Discv5DeriveKeysChild
import Proofs.Secp256k1PublicKey.Arithmetic
import ImportedProofs.Secp256k1PointAffine.Arithmetic
import ImportedProofs.Secp256k1LiftX.Reference
import Proofs.P256PointLoad.WordMemory

namespace Discv5.DeriveKeys

open Arm64 (Memory)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Discv5.Imported.Secp256k1LiftX (prime sqrtExponent)
open Crypto.Secp256k1.PublicKey (orderWords)

/-- The three linked constant pools use the same 400-byte suffix. Only the
offset from the start of the crypto image changes. -/
structure FieldConstants (m : Memory) (p : Address) : Prop where
  modulus : (readLimbs m p).value = prime
  inverse : m.read64 (p + 32#64) = 0xd838091dd2253531#64
  one : (readLimbs m (p + 40#64)).value = 0x1000003d1
  r2 : (readLimbs m (p + 72#64)).value = 0x1000007a2000e90a1
  order : readLimbs m (p + 104#64) = orderWords
  triple : (readLimbs m (p + 272#64)).value = 0x1500005025
  seven : (readLimbs m (p + 304#64)).value = 0x700001ab7
  inverseExponent : (readLimbs m (p + 336#64)).value = Discv5.Imported.Secp256k1PointAffine.inverseExponent
  squareExponent : (readLimbs m (p + 368#64)).value = sqrtExponent

theorem FieldConstants.keep {m n : Memory} {p : Address} (h : FieldConstants m p)
    (valid : (⟨p, 400⟩ : Region).Valid)
    (agree : ∀ a, (⟨p, 400⟩ : Region).Contains a → n.cells a = m.cells a) :
    FieldConstants n p := by
  have limbs (off : Nat) (fits : off + 32 ≤ 400) :
      readLimbs n (p + BitVec.ofNat 64 off) = readLimbs m (p + BitVec.ofNat 64 off) :=
    read_limbs_on valid agree off fits
  have initial : readLimbs n p = readLimbs m p := by simpa using limbs 0 (by decide)
  refine ⟨?_, (read_word_on valid agree 32 (by change 32 + 8 ≤ 400; decide)).trans h.inverse,
    ?_, ?_, (limbs 104 (by decide)).trans h.order, ?_, ?_, ?_, ?_⟩
  · rw [initial]; exact h.modulus
  · exact (congrArg (·.value) (limbs 40 (by decide))).trans h.one
  · exact (congrArg (·.value) (limbs 72 (by decide))).trans h.r2
  · exact (congrArg (·.value) (limbs 272 (by decide))).trans h.triple
  · exact (congrArg (·.value) (limbs 304 (by decide))).trans h.seven
  · exact (congrArg (·.value) (limbs 336 (by decide))).trans h.inverseExponent
  · exact (congrArg (·.value) (limbs 368 (by decide))).trans h.squareExponent

theorem FieldConstants.orderValue {m : Memory} {p : Address} (h : FieldConstants m p) :
    (readLimbs m (p + 104#64)).value = Discv5.Imported.Secp256k1PublicKey.order := by
  rw [h.order]
  decide +kernel

end Discv5.DeriveKeys
