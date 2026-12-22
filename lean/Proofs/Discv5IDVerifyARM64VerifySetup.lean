import Proofs.Discv5IDVerifyARM64VerifyCall
import Proofs.Discv5IDVerifyARM64Return
import ImportedProofs.Secp256k1Verify.ARM64.Baseline

namespace Discv5.IDVerify.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.HMACSHA256 (stackRegion stackRegion_slice stackRegion_aligned regionSlice regionSlice_inside
  regionSlice_valid readGrant_slice writeGrant_slice regionSlices_disjoint)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.ModPow (encodeMont)
open Discv5.Imported
open AES128GHASH.RV64 (octets)

namespace Verifier
export Secp256k1Verify.ARM64 (Entry CurveConstants images Routine linked)
end Verifier

set_option maxRecDepth 12000

structure VerifyTable (m : Memory) (base : BitVec 64) : Prop where
  modulus : (readLimbs m (base + 0x1248#64)).value = Secp256k1LiftX.prime
  inverse : m.read64 (base + 0x1268#64) = 0xd838091dd2253531#64
  one : (readLimbs m (base + 0x1270#64)).value = encodeMont Secp256k1LiftX.prime 1
  r2 : (readLimbs m (base + 0x1290#64)).value = 0x1000007a2000e90a1
  seven : (readLimbs m (base + 0x1378#64)).value = 0x700001ab7
  exponent : (readLimbs m (base + 0x13b8#64)).value = Secp256k1LiftX.sqrtExponent
  orderValue : (readLimbs m (base + BitVec.ofNat 64 Secp256k1Verify.ARM64.orderRecordOffset)).value =
    Secp256k1Verify.order
  orderInverse : m.read64 (base + BitVec.ofNat 64 (Secp256k1Verify.ARM64.orderRecordOffset + 32)) =
    BitVec.ofNat 64 Secp256k1Verify.montgomeryWord
  orderOne : (readLimbs m (base + BitVec.ofNat 64 (Secp256k1Verify.ARM64.orderRecordOffset + 40))).value =
    encodeMont Secp256k1Verify.order 1
  orderR2 : (readLimbs m (base + BitVec.ofNat 64 (Secp256k1Verify.ARM64.orderRecordOffset + 72))).value =
    Secp256k1Verify.montgomeryR2
  inverseExponent : (readLimbs m (base + BitVec.ofNat 64 Secp256k1Verify.ARM64.inverseExponentOffset)).value =
    Secp256k1Verify.order - 2
  lowS : (readLimbs m (base + BitVec.ofNat 64 Secp256k1Verify.ARM64.halfOrderOffset)).value = Secp256k1Verify.halfOrder
  gx : (readLimbs m (base + 0x1318#64)).value =
    0x9981e643e9089f48979f48c033fd129c231e295329bc66dbd7362e5a487e2097
  gy : (readLimbs m (base + 0x1338#64)).value =
    0xcf3f851fd4a582d670b6b59aac19c1368dfc5d5d1f1dc64db15ea6d2d3dbabe2
  b3 : (readLimbs m (base + 0x1358#64)).value = 0x1500005025
  exp : (readLimbs m (base + 0x1398#64)).value = Secp256k1PointAffine.inverseExponent

structure VerifyLinked (layout : LinkLayout) (s : State) : Prop where
  code : ∀ r, (Verifier.images (verifyAddress s.pc layout) r).CodeLoaded s.mem
  footprint : ∀ r i, i < (Verifier.images (verifyAddress s.pc layout) r).code.length →
    (verifyImage layout s).Contains ((Verifier.images (verifyAddress s.pc layout) r).base + BitVec.ofNat 64 i)
  aligned : (verifyAddress s.pc layout).toNat % 8 = 0
  grant : Readable s.mem (verifyImage layout s)
  table : VerifyTable s.mem (verifyAddress s.pc layout)
  separate : (stack s).Disjoint (verifyImage layout s)
  outputCode : (output s).Disjoint (verifyImage layout s)
  outputKey : (output s).Disjoint (callerKey s)
  outputSignature : (output s).Disjoint (callerSignature s)
  outputWrapper : (output s).Disjoint (wrapperCode s)
  continuationOutside : ¬ (verifyImage layout s).Contains (s.pc + 0x94#64)

theorem VerifyTable.preserve {m n : Memory} {r : Region}
    (table : VerifyTable m r.base) (valid : r.Valid) (size : r.bytes = 0x1418)
    (cells : ∀ p, r.Contains p → n.cells p = m.cells p) : VerifyTable n r.base := by
  have limbs (off : Nat) (fits : off + 32 ≤ 0x1418) :
      readLimbs n (r.base + BitVec.ofNat 64 off) = readLimbs m (r.base + BitVec.ofNat 64 off) :=
    read_limbs_on valid cells off (size ▸ fits)
  have word (off : Nat) (fits : off + 8 ≤ 0x1418) :
      n.read64 (r.base + BitVec.ofNat 64 off) = m.read64 (r.base + BitVec.ofNat 64 off) :=
    read_word_on valid cells off (size ▸ fits)
  constructor
  · rw [limbs 0x1248 (by decide +kernel)]
    exact table.modulus
  · rw [word 0x1268 (by decide +kernel)]
    exact table.inverse
  · rw [limbs 0x1270 (by decide +kernel)]
    exact table.one
  · rw [limbs 0x1290 (by decide +kernel)]
    exact table.r2
  · rw [limbs 0x1378 (by decide +kernel)]
    exact table.seven
  · rw [limbs 0x13b8 (by decide +kernel)]
    exact table.exponent
  · rw [limbs Secp256k1Verify.ARM64.orderRecordOffset (by decide +kernel)]
    exact table.orderValue
  · rw [word (Secp256k1Verify.ARM64.orderRecordOffset + 32) (by decide +kernel)]
    exact table.orderInverse
  · rw [limbs (Secp256k1Verify.ARM64.orderRecordOffset + 40) (by decide +kernel)]
    exact table.orderOne
  · rw [limbs (Secp256k1Verify.ARM64.orderRecordOffset + 72) (by decide +kernel)]
    exact table.orderR2
  · rw [limbs Secp256k1Verify.ARM64.inverseExponentOffset (by decide +kernel)]
    exact table.inverseExponent
  · rw [limbs Secp256k1Verify.ARM64.halfOrderOffset (by decide +kernel)]
    exact table.lowS
  · rw [limbs 0x1318 (by decide +kernel)]
    exact table.gx
  · rw [limbs 0x1338 (by decide +kernel)]
    exact table.gy
  · rw [limbs 0x1358 (by decide +kernel)]
    exact table.b3
  · rw [limbs 0x1398 (by decide +kernel)]
    exact table.exp

end Discv5.IDVerify.ARM64
