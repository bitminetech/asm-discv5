import ImportedProofs.Secp256k1ECDH.X86_64.AffineInput

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Secp256k1PointAffine.X86_64 (fieldRecord exponentRecord)
open Secp256k1PointDouble (prime)
open Secp256k1PointAffine (inverseExponent)
open Secp256k1PointMul.X86_64 (ValueAt modulus)

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

structure AffineConstants (t : Cpu) : Prop where
  fieldValue : (readLimbs t.mem (fieldRecord t).base).value = prime
  n0Value : (t.mem.readSize .q ((fieldRecord t).base + 32#64)).toNat = 0xd838091dd2253531
  montOne : (readLimbs t.mem ((fieldRecord t).base + 40#64)).value = 0x1000003d1
  exponentValue : (readLimbs t.mem (exponentRecord t).base).value = inverseExponent

theorem affine_constants {s t : Cpu} {a : Authority} (h : Entry s a) (pool : MulPool s)
    (slots : AffineStack s t) (frame : StackFrame s t) :
    AffineConstants t := by
  have values := pool.keep h frame
  have loc : fieldRecord t = modulus (mulBase s.rip) := by
    rw [slots.field]
    unfold regionSlice linked modulus mulBase
    rw [BitVec.add_assoc]
    rfl
  have inv := values.inverseValue
  have same := frame.value h.image.extent h.stackCode 0x2378 (by change _ ≤ 0x23b8; decide)
  constructor
  · rw [loc, ← value_read]
    exact values.modulusValue
  · rw [loc, inv]
    decide
  · rw [loc, ← value_read]
    exact values.oneValue
  · rw [slots.exponent, ← value_read]
    apply same.trans
    rw [value_read]
    exact h.inverseExponent

end Discv5.Imported.Secp256k1ECDH.X86_64
