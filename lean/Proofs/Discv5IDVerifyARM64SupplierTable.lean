import Proofs.Discv5IDVerifyARM64SupplierLift

namespace Discv5.IDVerify.Supplier.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned regionSlice regionSlice_valid regionSlice_inside
  regionSlices_disjoint)
open Crypto.Secp256k1.Verify.ARM64 (privateStack borrowScope frame keyBuffer messageBuffer
  signatureBuffer resultBuffer localSP)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Discv5.IDVerify.ARM64
open Discv5.MessageDecrypt.ARM64 (viewMemory viewMemory_readable viewMemory_writable)
open Discv5.Imported

set_option maxRecDepth 32000
set_option maxHeartbeats 3600000

variable {layout : LinkLayout} {s t u : State} {base : Addr}

open Crypto.Secp256k1.Verify (NativeWindow work inverseN orderRecord)
open Crypto.Secp256k1.Verify.ARM64 (framed destination primePool PointContext ScalarContext)
open Crypto.Secp256k1.ModPow.ARM64 (wrapperCode multiplierCode)
open Crypto.Secp256k1.Sign (order)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.ModPow (encodeMont)

structure Table (m : Memory) (b : Addr) : Prop extends Literals m b where
  field : LiftTable m (primePool b)
  triple : (readLimbs m (primePool b + 272#64)).value = Crypto.Secp256k1.PointAdd.coefficient.raw.val
  reciprocal : (readLimbs m (primePool b + 336#64)).value = Crypto.Secp256k1.PointAffine.exponent
  modulus : (readLimbs m (primePool b + 104#64)).value = order
  inverse : (m.read64 (primePool b + 136#64)).toNat = inverseN
  one : (readLimbs m (primePool b + 144#64)).value = encodeMont order 1
  exponent : (readLimbs m (primePool b + 400#64)).value = order - 2

theorem Table.transfer {m n : Memory} (h : Table m base)
    (valid : (pool base).Valid)
    (cells : ∀ p, (pool base).Contains p → n.cells p = m.cells p) : Table n base := by
  have keep (off : Nat) (fits : off + 32 ≤ 464) :
      readLimbs n (primePool base + BitVec.ofNat 64 off) =
      readLimbs m (primePool base + BitVec.ofNat 64 off) :=
    read_limbs_on valid cells off fits
  have word : n.read64 (primePool base + 136#64) = m.read64 (primePool base + 136#64) :=
    read_word_on valid cells 136 (by change 136 + 8 ≤ 464; decide)
  refine ⟨h.toLiterals.transfer valid cells,h.field.transfer valid cells,?_,?_,?_,?_,?_,?_⟩
  · rw [keep 272 (by decide),h.triple]
  · rw [keep 336 (by decide),h.reciprocal]
  · rw [keep 104 (by decide),h.modulus]
  · rw [word,h.inverse]
  · rw [keep 144 (by decide),h.one]
  · rw [keep 400 (by decide),h.exponent]

theorem Site.window (z : Site base t) : NativeWindow (framed t).mem (localSP t) 928 := by
  have grant := z.stack_access 0 1760 (by decide)
  have eq : work (localSP t) 928 = regionSlice (privateStack t) 0 1760 := by
    unfold work localSP privateStack stackRegion regionSlice
    rw [BitVec.sub_sub,BitVec.add_zero]
    rfl
  rw [← eq] at grant
  exact ⟨z.geom.space,grant.1.read,grant.2.write⟩

theorem Table.projected (h : Table t.mem base) : Table (project base t).mem base :=
  ⟨⟨⟨h.values.square,h.values.x,h.values.y,h.values.z⟩,h.half⟩,
    ⟨h.field.modulus,h.field.inverse,h.field.one,h.field.square,h.field.seven,h.field.power⟩,
    h.triple,h.reciprocal,h.modulus,h.inverse,h.one,h.exponent⟩

end Discv5.IDVerify.Supplier.ARM64
