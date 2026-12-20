import ImportedProofs.Secp256k1Sign.RecordSignLoaderX86_64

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

open Crypto.Secp256k1.Sign.X86_64 (Front Invocation)

variable {state work base : Address} {s : Cpu} {a : Authority}
    (pos : SignPosition state work s) (room : SignSpace state work 1992)
    (grants : SignGrant a state work base s) (images : SignImages a base s)

include pos room grants images

theorem SignPosition.front (pc : s.rip = base) (live : s.ms = none)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    Front false .linux base a s := by
  exact ⟨pos.initial room grants pc live link,(images.scalar s (fun _ _ => rfl)).point.code,pos.caller room⟩

theorem SignPosition.invocation (pc : s.rip = base) (live : s.ms = none)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) (forward : s.flags.df = false) :
    Invocation false .linux base a s := by
  refine ⟨pos.front room grants images pc live link,pos.loader room grants images forward,?_,?_,
    pos.area room,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pos.message_eq]
    exact ⟨room.message_valid,fun p hit => grants.bufferRead.grant _ (room.message_inside p hit)⟩
  · rw [pos.output_eq]
    exact ⟨room.result_valid,fun p hit => grants.bufferWrite.grant _ (room.result_inside p hit)⟩
  · rw [pos.output];exact grants.clear 104 (by decide)
  · rw [pos.key];exact room.key
  · rw [pos.digest];exact room.aligned_buffers.1
  · rw [pos.output];exact room.aligned_buffers.2
  · rw [pos.key_eq,pos.output_eq];exact room.key_result
  · rw [pos.message_eq,pos.output_eq];exact room.message_result
  · rw [pos.key_eq];exact (pos.work_inside room).away room.lower_key
  · rw [pos.message_eq];exact (pos.work_inside room).away room.lower_message

end Discv5.RecordBuild.X86_64
