import ImportedProofs.Secp256k1Sign.RecordSignGrantX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Region Address)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside regionSlice_valid)
open Crypto.Secp256k1.Sign (Within OutputArea)
open Crypto.Secp256k1.Sign.X86_64 (frame privateStack localBase input messageBuffer resultBuffer CallerLayout spills_base)
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

open Crypto.Baseline (Authority)
open Crypto.P256.PointLoad.X86_64 (Readable Writable)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.Sign.X86_64 (Initial primePool orderPool returnSlot)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256 (regionSlices_disjoint)

open Crypto.ARM64.Imported (caller_region_read)
open Crypto.Secp256k1.Sign (SourceTable)
open Crypto.Secp256k1.Sign.X86_64 (Loader ScalarContext MacImages destination SameImage macSystem Allowed)

structure SignImages (a : Authority) (base : Address) (s : Cpu) : Prop where
  constants : SourceTable (byteView s.mem) (primePool base)
  scalar : ∀ t, SameImage s t → ScalarContext .linux base a (localBase s) (primePool base + 104#64) t
  mac : ∀ t, SameImage s t → MacImages false (macSystem .linux) (base + destination .linux .mac) (localBase s) t a
  hmac : canonical (base + destination .linux .mac) = true
  link : ∀ j, canonical (base + BitVec.ofNat 64
    (Crypto.Secp256k1.Sign.X86_64.site (Crypto.Secp256k1.Sign.X86_64.macSite j)) + 5#64) = true
  target : canonical (base + 0x784#64) = true
  exitTarget : canonical (base + 0x7b6#64) = true
  retry : canonical (base + 0x3ab#64) = true

variable {state work base : Address} {s : Cpu} {a : Authority}
    (pos : SignPosition state work s) (room : SignSpace state work 1992)
    (grants : SignGrant a state work base s) (images : SignImages a base s)

include grants in
theorem SignGrant.constant_read (k : Nat) (fit : k + 32 ≤ 464) :
    Allowed a false (primePool base + BitVec.ofNat 64 k) := by
  intro i p hit
  obtain ⟨j,hj,rfl⟩ := hit
  change j < 8 at hj
  apply grants.table.grant
  change (literalRegion base).Contains (primePool base + BitVec.ofNat 64 k + BitVec.ofNat 64 (8 * i.val) +
    BitVec.ofNat 64 j)
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ grants.table.valid _ (by
    change k + (8 * i.val + j) < 464
    omega)

include pos room grants in
theorem SignPosition.literal_clear (i : Nat) (hi : i < 464) :
    ¬(frame s).Contains (primePool base + BitVec.ofNat 64 i) :=
  fun hit => grants.apart _ ⟨pos.frame_inside room _ hit,caller_region_contains_offset _ grants.table.valid i hi⟩

include pos room grants images in
theorem SignPosition.loader (forward : s.flags.df = false) : Loader false .linux base a s := by
  have off := pos.literal_clear room grants
  refine ⟨images.scalar,images.mac,images.constants,?_,fun i hi => off i (by omega),?_,forward,images.hmac,images.link,images.target,images.exitTarget,images.retry⟩
  · exact ⟨grants.constant_read 176 (by decide),
      grants.constant_read 208 (by decide),
      grants.constant_read 240 (by decide),
      grants.constant_read 40 (by decide)⟩
  · intro i hi
    have valid := regionSlice_valid _ 920 1064 room.valid (by change 920 + 1064 ≤ 1992;decide)
    rw [← pos.frame_window] at valid
    exact Nat.le_trans (by decide : 1000 ≤ 1064) (caller_outside_delta _ valid _ (off i (by omega)))

end Discv5.RecordBuild.X86_64
