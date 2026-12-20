import ImportedProofs.Secp256k1Sign.RecordSignLoaderRISCV64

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

open Crypto.Secp256k1.Sign.RISCV64 (Front Invocation ImagesLoaded)

variable {state work base : Address} {s : CPU}
    (pos : SignPosition state work s) (room : SignSpace state work 2224)
    (grants : SignGrant state work base s) (images : SignImages base s)

include pos room grants images

theorem SignPosition.front (pc : s.pc = base) (link : s.reg 1 &&& ~~~(1#64) = s.reg 1) :
    Front base s := by
  have context := (images.scalar s (fun _ _ => rfl)).point
  refine ⟨pos.initial room grants pc link,⟨context.code,context.exec,?_,?_⟩,pos.caller room⟩
  · have align := room.aligned
    have low := room.available
    change (s.reg 2 - 1120#64).toNat % 8 = 0
    rw [pos.top];bv_omega
  · rw [order_slice]
    change (primePool base + 104#64).toNat % 8 = 0
    have aligned := images.aligned
    bv_omega

theorem SignPosition.invocation (pc : s.pc = base) (link : s.reg 1 &&& ~~~(1#64) = s.reg 1) :
    Invocation base s := by
  refine ⟨pos.front room grants images pc link,pos.loader room grants images,?_,?_,
    pos.area room,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pos.message_eq]
    exact ⟨room.message_valid,fun p hit => grants.bufferRead.read _ (room.message_inside p hit)⟩
  · rw [pos.output_eq]
    exact ⟨room.result_valid,fun p hit => grants.bufferWrite.write _ (room.result_inside p hit)⟩
  · rw [pos.output];exact grants.clear 104 (by decide)
  · rw [pos.output,half_address];exact grants.clear 432 (by decide)
  · rw [pos.key];exact room.key
  · rw [pos.digest];exact room.aligned_buffers.1
  · rw [pos.output];exact room.aligned_buffers.2
  · rw [pos.key_eq,pos.output_eq];exact room.key_result
  · rw [pos.message_eq,pos.output_eq];exact room.message_result
  · rw [pos.key_eq];exact (pos.work_inside room).away room.lower_key
  · rw [pos.message_eq];exact (pos.work_inside room).away room.lower_message

omit pos room grants in
theorem SignImages.loaded : ImagesLoaded base s := by
  have p := (images.scalar s (fun _ _ => rfl)).point
  exact ⟨p.code,p.mul.loaded,p.affine.code⟩

end Discv5.RecordBuild.RISCV64
