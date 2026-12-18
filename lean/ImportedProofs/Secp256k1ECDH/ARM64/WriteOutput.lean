import ImportedProofs.Secp256k1ECDH.ARM64.PublishArea

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (Word LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.P256.ModPow.ARM64 (mask_aligned)
open Crypto.HMACSHA256 (frame_base_end)
open Secp256k1PublicKey.ARM64 (Published compressedAt publish)
open Secp256k1Decompress.ARM64 (serial_readable)
open Secp256k1PointAdd.ARM64 (Readable Writable read_block write_block read_limbs_eq)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem ReadyToPublish.write {s u t : State} {i events} (ready : ReadyToPublish s u t i)
    (h : Entry s) (path : LinkedExecution (images s.pc) s events t) :
    LinkedExecution (images s.pc) t (decodedEvents publish t) (runDecoded publish t) ∧
      (decodedEvents publish t).length = 15 ∧ Published t (runDecoded publish t) ∧
      compressedAt (runDecoded publish t).mem (s.readReg64 .x2) = publicationBytes t := by
  have valid := h.slotValid ready.coordinatesAt (by decide)
  have xy : Readable (coordinates t) t.mem :=
    fun p hp => serial_readable path p 1
      (h.stackGrant.toReadable.bytes p (h.substack ready.coordinatesAt (by decide) p hp))
  have out : Writable (output s) t.mem := by
    intro p hit
    rw [Arm64.Memory.canWrite, allPerm_eq_of_perm path.keeps_permissions]
    exact h.outputGrant.writes p hit
  have y := caller_region_read _ _ valid xy 32 8 (by change 32 + 8 ≤ 64; decide)
  let tag := ((t.mem.read64 (t.sp + 256#64) &&& 1#64) ||| 2#64).setWidth 8
  let tagged := t.mem.write8 (t.readReg64 .x20) tag
  have xread : Readable (coordinates t) tagged :=
    fun p hp => canRead_write8 _ _ _ _ _ (xy p hp)
  have srcX (p : Word) (inRange : (coordinates t).Contains p) : p ≠ t.readReg64 .x20 := by
    rintro rfl
    exact ready.separated h _ ⟨inRange, ready.tag h⟩
  have xValue := read_limbs_eq (m := tagged) (n := t.mem) (coordinates t) valid 0
    (by change 32 ≤ 64; decide) (fun p hp => by simp [tagged, Arm64.Memory.write8, srcX p hp])
  have aligned : t.spAligned = true := by
    apply beq_iff_eq.mpr
    apply mask_aligned
    rw [ready.sp]
    have top := frame_base_end s.sp 384 (by have := h.stackSize; omega)
    have := h.stackAligned
    omega
  obtain ⟨done, bytes⟩ := publish_effect t aligned
    (by simpa [coordinates, BitVec.add_assoc] using y)
    (out _ (ready.tag h))
    (by rw [ready.dest]; exact write_block h.outputGrant.toReadable.valid out 1 (by change 33 ≤ 33; decide))
    (by simpa only [coordinates, BitVec.add_zero] using read_block valid xread 0 (by change 32 ≤ 64; decide))
    (by simpa only [coordinates, BitVec.add_zero] using xValue)
  have code := path.keeps_code (h.code .wrapper)
  refine ⟨wrapper_fragment publish_code.1 ready.pc code (done.live.trans ready.live), ?_, done, ?_⟩
  · rw [Crypto.HMACSHA256.ARM64.decodedEvents_length]; rfl
  · rw [← ready.dest]; exact bytes

end Discv5.Imported.Secp256k1ECDH.ARM64
