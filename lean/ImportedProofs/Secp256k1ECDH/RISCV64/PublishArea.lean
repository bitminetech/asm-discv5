import ImportedProofs.Secp256k1ECDH.RISCV64.Success
import ImportedProofs.Secp256k1ECDH.RISCV64.Publish

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta cells_write8_outside)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.P256.ModAdd.ARM64 (writeLimbs)

set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

def coordinates (t : CPU) : Region := ⟨t.reg 2 + 224#64, 64⟩

theorem ReadyToPublish.coordinatesAt {s u t : CPU} {i} (ready : ReadyToPublish s u t i) :
    coordinates t = regionSlice (stack s) 1216 64 := by
  unfold coordinates regionSlice stack Crypto.HMACSHA256.stackRegion
  rw [ready.sp]
  congr 1; bv_omega

theorem ReadyToPublish.separated {s u t : CPU} {i} (ready : ReadyToPublish s u t i)
    (h : Entry s) : (coordinates t).Disjoint (destination s) :=
  fun p hit => h.stackOutput p ⟨h.substack ready.coordinatesAt (by decide) p hit.1, hit.2⟩

theorem ReadyToPublish.tag {s u t : CPU} {i} (ready : ReadyToPublish s u t i)
    (h : Entry s) : (destination s).Contains (t.reg 18) := by
  rw [ready.dest]
  simpa [destination] using caller_region_contains_offset _ h.outputWrite.extent 0 (by change 0 < 33; decide)

theorem published_frame {s t : CPU} (h : Entry s) (dst : t.reg 18 = s.reg 12)
    (p : Addr) (outside : ¬(destination s).Contains p) : (published t).mem.cells p = t.mem.cells p := by
  have next := (publish_effect t).memory
  rw [next]
  have slice : (regionSlice (destination s) 1 32).Valid :=
    regionSlice_valid _ _ _ h.outputWrite.extent (by change 33 ≤ 33; decide)
  have off := caller_outside_delta _ slice p (fun inside =>
    outside (regionSlice_inside _ _ _ h.outputWrite.extent (by change 33 ≤ 33; decide) _ inside))
  change 32 ≤ (p - (s.reg 12 + 1#64)).toNat at off
  unfold writeLimbs Crypto.P256.ModAdd.ARM64.wordAt
  rw [writeWords_outside _ _ _ 4 _ (by rw [dst]; exact off)]
  unfold taggedMemory
  apply cells_write8_outside
  intro eq
  apply outside
  rw [eq,dst]
  simpa only [BitVec.add_zero] using caller_region_contains_offset _ h.outputWrite.extent 0 (by change 0 < 33; decide)

end Discv5.Imported.Secp256k1ECDH.RISCV64
