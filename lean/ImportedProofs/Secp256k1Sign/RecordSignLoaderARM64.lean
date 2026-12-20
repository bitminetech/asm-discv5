import ImportedProofs.Secp256k1Sign.RecordSignGrantARM64

namespace Discv5.RecordBuild.ARM64
open Arm64
open Crypto.Baseline (Region Address)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside regionSlice_valid)
open Crypto.Secp256k1.Sign (Within OutputArea)
open Crypto.Secp256k1.Sign.ARM64 (frame privateStack localBase input messageBuffer resultBuffer CallerLayout)
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

open Crypto.Baseline (Authority)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.Sign.ARM64 (Initial primePool orderPool)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModPow.ARM64 (mask_aligned)

open Crypto.ARM64.Imported (caller_region_read)
open Crypto.Secp256k1.Sign (SourceTable)
open Crypto.Secp256k1.Sign.ARM64 (Loader ScalarContext MacImages destination SameImage macSystem)

structure SignImages (a : Authority) (base : Address) (s : State) : Prop where
  constants : SourceTable s.mem (primePool base)
  scalar : ∀ t, SameImage s t → ScalarContext .linux base (localBase s) (primePool base + 104#64) t
  mac : ∀ t, SameImage s t → MacImages false (macSystem .linux) (base + destination .linux .mac) (localBase s) t a
  code : (Crypto.Secp256k1.Sign.ARM64.program .linux base ()).CodeLoaded s.mem

variable {state work base : Address} {s : State} {a : Authority}
    (pos : SignPosition state work s) (room : SignSpace state work 2032)
    (grants : SignGrant state work base s) (images : SignImages a base s)

include grants in
theorem SignGrant.constant_read (k : Nat) (fit : k + 32 ≤ 464) :
    Crypto.Secp256k1.ECDH.ARM64.Reads s.mem (primePool base + BitVec.ofNat 64 k) := by
  intro i
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact caller_region_read _ _ grants.table.valid grants.table.read _ _
    (by change k + 8 * i.val + 8 ≤ 464;omega)

include pos room grants in
theorem SignPosition.literal_clear (i : Nat) (hi : i < 464) :
    ¬(frame s).Contains (primePool base + BitVec.ofNat 64 i) :=
  fun hit => grants.apart _ ⟨pos.frame_inside room _ hit,caller_region_contains_offset _ grants.table.valid i hi⟩

include pos room grants images in
theorem SignPosition.loader : Loader false .linux base a s := by
  have off := pos.literal_clear room grants
  refine ⟨images.scalar,images.mac,images.constants,?_,fun i hi => off i (by omega),?_⟩
  · exact ⟨grants.constant_read 176 (by decide),
      grants.constant_read 208 (by decide),
      grants.constant_read 240 (by decide),
      grants.constant_read 40 (by decide)⟩
  · intro i hi
    have valid := regionSlice_valid _ 928 1104 room.valid (by change 928 + 1104 ≤ 2032;decide)
    rw [← pos.frame_window] at valid
    exact Nat.le_trans (by decide : 1000 ≤ 1104) (caller_outside_delta _ valid _ (off i (by omega)))

end Discv5.RecordBuild.ARM64
