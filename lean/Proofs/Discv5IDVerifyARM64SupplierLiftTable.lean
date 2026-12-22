import Proofs.Discv5IDVerifyARM64SupplierFrame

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

open Crypto.Secp256k1.Verify.ARM64 (framed liftBase liftStart pointed_effect primePool)
open Crypto.Secp256k1.LiftX.ARM64 (inputBuffer outputBuffer stackBuffer modulusTable
  sevenTable exponentTable powerBase)
open Crypto.Secp256k1.ModPow.ARM64 (wrapperCode multiplierCode)
open Crypto.Secp256k1.Verify (Within)
open Crypto.Secp256k1.LiftX (exponent montgomery)
open Crypto.Secp256k1.PointAdd (prime)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)

structure LiftTable (m : Memory) (p : Addr) : Prop where
  modulus : (readLimbs m p).value = prime
  inverse : (m.read64 (p + 32#64)).toNat = 0xd838091dd2253531
  one : (readLimbs m (p + 40#64)).value = Crypto.P256.ModPow.encodeMont prime 1
  square : (readLimbs m (p + 72#64)).value = Crypto.P256.ModMul.radix ^ 2 % prime
  seven : (readLimbs m (p + 304#64)).value = montgomery 7
  power : (readLimbs m (p + 368#64)).value = exponent

theorem LiftTable.transfer {m n : Memory} (h : LiftTable m (primePool base))
    (valid : (pool base).Valid)
    (cells : ∀ p, (pool base).Contains p → n.cells p = m.cells p) :
    LiftTable n (primePool base) := by
  have keep (off : Nat) (fits : off + 32 ≤ 464) :
      readLimbs n (primePool base + BitVec.ofNat 64 off) =
      readLimbs m (primePool base + BitVec.ofNat 64 off) :=
    read_limbs_on valid cells off fits
  have word : n.read64 (primePool base + 32#64) = m.read64 (primePool base + 32#64) :=
    read_word_on valid cells 32 (by change 32 + 8 ≤ 464; decide)
  have atZero := keep 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at atZero
  constructor
  · rw [atZero,h.modulus]
  · rw [word,h.inverse]
  · rw [keep 40 (by decide),h.one]
  · rw [keep 72 (by decide),h.square]
  · rw [keep 304 (by decide),h.seven]
  · rw [keep 368 (by decide),h.power]

theorem lift_modulus (b : Addr) :
    modulusTable (liftBase b) = regionSlice (pool b) 0 104 := by
  change (⟨b + 800#64 + 3888#64,104⟩ : Region) = ⟨b + 4688#64 + 0#64,104⟩
  rw [BitVec.add_assoc,BitVec.add_zero]; rfl

theorem lift_seven (b : Addr) :
    sevenTable (liftBase b) = regionSlice (pool b) 304 32 := by
  change (⟨b + 800#64 + 4192#64,32⟩ : Region) = ⟨b + 4688#64 + 304#64,32⟩
  rw [BitVec.add_assoc,BitVec.add_assoc b]; rfl

theorem lift_power (b : Addr) :
    exponentTable (liftBase b) = regionSlice (pool b) 368 32 := by
  change (⟨b + 800#64 + 4256#64,32⟩ : Region) = ⟨b + 4688#64 + 368#64,32⟩
  rw [BitVec.add_assoc,BitVec.add_assoc b]; rfl

theorem lift_power_text (b : Addr) :
    wrapperCode (powerBase (liftBase b)) = text b (.lift .power) := by rfl

theorem lift_mul_text (b : Addr) :
    multiplierCode (powerBase (liftBase b)) = text b (.lift (.field .mul)) := by rfl

theorem Site.lift_stack (z : Site base t) :
    stackBuffer (liftStart t) = regionSlice (privateStack t) 448 480 := by
  unfold stackBuffer privateStack stackRegion regionSlice
  rw [z.launch.called.stack,(pointed_effect z.launch.initial).stack]
  simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl

theorem Site.lift_output (z : Site base t) :
    outputBuffer (liftStart t) = regionSlice (privateStack t) 928 96 := by
  have out : (liftStart t).readReg64 .x1 = localSP t :=
    (z.launch.called.saved 1 (by decide)).trans (pointed_effect z.launch.initial).dest
  unfold outputBuffer privateStack stackRegion regionSlice
  rw [out]
  unfold localSP
  simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl

theorem Site.lift_input (z : Site base t) : inputBuffer (liftStart t) = keyBuffer t := by
  have key : (liftStart t).readReg64 .x0 = t.readReg64 .x0 :=
    (z.launch.called.saved 0 (by decide)).trans (pointed_effect z.launch.initial).input
  rw [inputBuffer,key]
  rfl

end Discv5.IDVerify.Supplier.ARM64
