import ImportedProofs.Secp256k1ECDH.ARM64.AffineInput

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (Word)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Secp256k1PointAffine.ARM64 (fieldRecord exponentRecord)
open Secp256k1PointDouble (prime)
open Secp256k1PointAffine (inverseExponent)
open Secp256k1PointMul.ARM64 (ValueAt modulus)

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

structure AffineConstants (t : State) : Prop where
  fieldValue : (readLimbs t.mem (fieldRecord t).base).value = prime
  n0Value : (t.mem.read64 ((fieldRecord t).base + 32#64)).toNat = 0xd838091dd2253531
  montOne : (readLimbs t.mem ((fieldRecord t).base + 40#64)).value = 0x1000003d1
  exponentValue : (readLimbs t.mem (exponentRecord t).base).value = inverseExponent

theorem affine_constants {s t : State} (h : Entry s) (pool : MulPool s)
    (slots : AffineStack s t) (frame : StackFrame s t)
    (exponent : (readLimbs s.mem (s.pc + 0x1a88#64)).value = inverseExponent) :
    AffineConstants t := by
  have values := pool.keep h frame
  have loc : fieldRecord t = modulus (mulBase s.pc) := by
    rw [slots.field]
    unfold regionSlice linked modulus mulBase
    rw [BitVec.add_assoc]
    rfl
  have inv := values.inverseValue
  have same := frame.value h.imageGrant.valid h.stackCode 0x1a88 (by change _ ≤ 0x1ac8; decide)
  constructor
  · rw [loc]
    exact values.modulusValue
  · rw [loc, inv]
    decide
  · rw [loc]
    exact values.oneValue
  · rw [slots.exponent]
    apply same.trans
    exact exponent

end Discv5.Imported.Secp256k1ECDH.ARM64
