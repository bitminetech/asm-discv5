import ImportedProofs.Secp256k1ECDH.ARM64.Success
import ImportedProofs.Secp256k1ECDH.ARM64.Publish

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (Word)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta cells_write8_outside)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Secp256k1PublicKey.ARM64 (publishedMemory)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

def coordinates (t : State) : Region := ⟨t.sp + 224#64, 64⟩

theorem ReadyToPublish.coordinatesAt {s u t : State} {i} (ready : ReadyToPublish s u t i) :
    coordinates t = regionSlice (stack s) 1152 64 := by
  unfold coordinates regionSlice stack Crypto.HMACSHA256.stackRegion
  rw [ready.sp]
  congr 1; bv_omega

theorem ReadyToPublish.separated {s u t : State} {i} (ready : ReadyToPublish s u t i)
    (h : Entry s) : (coordinates t).Disjoint (output s) :=
  fun p hit => h.stackOutput p ⟨h.substack ready.coordinatesAt (by decide) p hit.1, hit.2⟩

theorem ReadyToPublish.tag {s u t : State} {i} (ready : ReadyToPublish s u t i)
    (h : Entry s) : (output s).Contains (t.readReg64 .x20) := by
  rw [ready.dest]
  simpa [output] using caller_region_contains_offset _ h.outputGrant.toReadable.valid 0 (by change 0 < 33; decide)

theorem published_frame {s t : State} (h : Entry s) (dst : t.readReg64 .x20 = s.readReg64 .x2)
    (p : Word) (outside : ¬ (output s).Contains p) : (publishedMemory t).cells p = t.mem.cells p := by
  have valid := h.outputGrant.toReadable.valid
  have slice := regionSlice_valid (output s) 1 32 valid (by change 33 ≤ 33; decide)
  have off := caller_outside_delta _ slice p (fun inside =>
    outside (regionSlice_inside _ _ _ valid (by change 33 ≤ 33; decide) p inside))
  change 32 ≤ (p - (s.readReg64 .x2 + 1#64)).toNat at off
  unfold publishedMemory Crypto.P256.ModAdd.ARM64.writeLimbs Crypto.P256.ModAdd.ARM64.wordAt
  rw [writeWords_outside _ _ _ 4 _ (by rw [dst]; exact off)]
  apply cells_write8_outside
  intro eq
  apply outside
  rw [eq, dst]
  simpa [output] using caller_region_contains_offset _ valid 0 (by change 0 < 33; decide)

end Discv5.Imported.Secp256k1ECDH.ARM64
