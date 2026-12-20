import ImportedProofs.Secp256k1Sign.RecordSignLoaderARM64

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

open Crypto.Secp256k1.Sign.ARM64 (Front Invocation)

variable {state work base : Address} {s : State} {a : Authority}
    (pos : SignPosition state work s) (room : SignSpace state work 2032)
    (grants : SignGrant state work base s) (images : SignImages a base s)

include pos room grants images

theorem SignPosition.front (pc : s.pc = base) (live : s.status = .Running) :
    Front false .linux base a s := by
  exact ⟨pos.initial room grants pc live,images.code,pos.caller room⟩

theorem SignPosition.invocation (pc : s.pc = base) (live : s.status = .Running) :
    Invocation false .linux base a s := by
  refine ⟨pos.front room grants images pc live,pos.loader room grants images,?_,?_,
    pos.area room,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pos.message_eq]
    exact ⟨room.message_valid,fun p hit => grants.bufferRead.read _ (room.message_inside p hit)⟩
  · rw [pos.output_eq]
    exact ⟨room.result_valid,fun p hit => grants.bufferWrite.write _ (room.result_inside p hit)⟩
  · rw [pos.output];exact grants.clear 104 (by decide)
  · rw [pos.key];exact room.key
  · rw [pos.digest];exact room.aligned_buffers.1
  · rw [pos.output];exact room.aligned_buffers.2
  · rw [pos.key_eq,pos.output_eq];exact room.key_result
  · rw [pos.message_eq,pos.output_eq];exact room.message_result
  · rw [pos.key_eq];exact (pos.work_inside room).away room.lower_key
  · rw [pos.message_eq];exact (pos.work_inside room).away room.lower_message

end Discv5.RecordBuild.ARM64
