import ImportedProofs.Secp256k1Sign.RecordSignGrantRISCV64

namespace Discv5.RecordBuild.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (Region Address)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside regionSlice_valid)
open Crypto.Secp256k1.Sign (Within OutputArea)
open Crypto.Secp256k1.Sign.RISCV64 (frame privateStack localBase input messageBuffer resultBuffer CallerLayout)
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

open Crypto.Baseline (Authority)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.Sign.RISCV64 (Initial primePool orderPool)
open Crypto.ARM64.Imported (caller_region_contains_offset)

open Crypto.ARM64.Imported (caller_region_read)
open Crypto.Secp256k1.Sign (SourceTable)
open Crypto.Secp256k1.Sign.RISCV64 (Loader ScalarContext MacImages destination SameImage halfOrder)

structure SignImages (base : Address) (s : CPU) : Prop where
  constants : SourceTable s.mem (primePool base)
  scalar : ∀ t, SameImage s t → ScalarContext base (localBase s) (primePool base + 104#64) t
  mac : ∀ t, SameImage s t → MacImages (base + destination .mac) (localBase s) t
  half : readLimbs s.mem (primePool base + 432#64) = halfOrder
  aligned : (primePool base).toNat % 8 = 0

theorem half_address (base : Address) : base + 0x25f8#64 = primePool base + 432#64 := by
  rw [primePool,BitVec.add_assoc];rfl

variable {state work base : Address} {s : CPU}
    (pos : SignPosition state work s) (room : SignSpace state work 2224)
    (grants : SignGrant state work base s) (images : SignImages base s)

include grants in
theorem SignGrant.constant_read (k : Nat) (fit : k + 32 ≤ 464)
    (aligned : (primePool base).toNat % 8 = 0) (multiple : k % 8 = 0) :
    Crypto.Secp256k1.Sign.RISCV64.Readable s.mem (primePool base + BitVec.ofNat 64 k) := by
  intro i
  change (((primePool base + BitVec.ofNat 64 k + BitVec.ofNat 64 (8 * i.val)).toNat % 8 == 0) && s.mem.canRead _ 8) = true
  rw [Bool.and_eq_true,beq_iff_eq]
  constructor
  · have low := grants.table.valid
    change (primePool base).toNat + 464 ≤ 2^64 at low
    have hi := i.isLt
    rw [BitVec.add_assoc,← BitVec.ofNat_add,offset_nat (by omega)]
    omega
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact caller_region_read _ _ grants.table.valid grants.table.read _ _
    (by change k + 8 * i.val + 8 ≤ 464;omega)

include pos room grants in
theorem SignPosition.literal_clear (i : Nat) (hi : i < 464) :
    ¬(frame s).Contains (primePool base + BitVec.ofNat 64 i) :=
  fun hit => grants.apart _ ⟨pos.frame_inside room _ hit,caller_region_contains_offset _ grants.table.valid i hi⟩

include pos room grants images in
theorem SignPosition.loader : Loader base s := by
  have off := pos.literal_clear room grants
  refine ⟨images.scalar,images.mac,images.constants,?_,fun i hi => off i (by omega),?_,?_,?_,?_,?_⟩
  · exact ⟨grants.constant_read 176 (by decide) images.aligned (by decide),
      grants.constant_read 208 (by decide) images.aligned (by decide),
      grants.constant_read 240 (by decide) images.aligned (by decide),
      grants.constant_read 40 (by decide) images.aligned (by decide)⟩
  · intro i hi
    have valid := regionSlice_valid _ 992 1120 room.valid (by change 992 + 1120 ≤ 2224;decide)
    rw [← pos.frame_window] at valid
    exact Nat.le_trans (by decide : 1000 ≤ 1120) (caller_outside_delta _ valid _ (off i (by omega)))
  · rw [half_address];exact images.half
  · intro i hi
    rw [half_address,BitVec.add_assoc,← show BitVec.ofNat 64 432 = 432#64 from rfl,← BitVec.ofNat_add]
    exact off _ (by omega)
  · intro i hi hit
    have atPool := caller_region_contains_offset _ grants.table.valid (432 + i)
      (by change 432 + i < 464;omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at atPool
    rw [half_address] at hit
    exact grants.apart _ ⟨pos.work_inside room _ hit,atPool⟩
  · rw [half_address];exact grants.constant_read 432 (by decide) images.aligned (by decide)

end Discv5.RecordBuild.RISCV64
