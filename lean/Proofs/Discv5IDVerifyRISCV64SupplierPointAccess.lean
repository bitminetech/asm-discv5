import Proofs.Discv5IDVerifyRISCV64SupplierGrants
import Proofs.Discv5IDVerifyRISCV64SupplierLift

namespace Discv5.IDVerify.Supplier.RISCV64
open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset caller_outside_delta)
set_option maxHeartbeats 5500000
set_option maxRecDepth 35000

open Crypto.Secp256k1.Verify (ClearRange Space Within work slotAt)
open Crypto.Secp256k1.Verify.RISCV64 (frame Initial framed framed_outside Launch liftStart localSP liftBase
  pointed_effect keyBuffer resultBuffer signatureBuffer messageBuffer)
open Crypto.Secp256k1
open Crypto.Secp256k1.LiftX.RISCV64 (stackBuffer outputBuffer inputBuffer modulusTable sevenTable exponentTable)
open Crypto.HMACSHA256 (regionSlices_disjoint)
attribute [local irreducible] liftStart framed

open Crypto.Secp256k1.Verify.RISCV64 (primePool Grants request ScalarContext Invocation)
open Crypto.Secp256k1.Sign (SourceTable order digest_kept)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Secp256k1.Verify (NativeWindow OrderAt)
open Crypto.Secp256k1.Verify.RISCV64 (ImagesLoaded PointContext)

private theorem even_mask {x : Addr} (even : x.toNat % 2 = 0) :
    x &&& ~~~(1#64) = x := by
  ext i hi
  rw [BitVec.getElem_and, BitVec.getElem_not]
  cases i with
  | zero => simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, even]
  | succ i => simp

namespace Entry
variable {s : CPU} (h : Entry s)
include h

theorem native : NativeWindow (framed s).mem (localSP s) 992 := by
  rw [← h.lift_mem]
  exact ⟨h.space,fun p hit => h.read (h.stackRead.bytes _ (h.window p hit)),
    fun p hit => h.write (h.stackWrite.bytes _ (h.window p hit))⟩

theorem pool_read (i n : Nat) (align : i % 8 = 0) (fit : i + n ≤ 6536) :
    let r := regionSlice (linked s) i n
    ModPow.RISCV64.Readable (framed s).mem r ∧ (work (localSP s) 992).Disjoint r := by
  have x := h.image_slice i n align fit
  rw [← h.lift_mem]
  exact ⟨x.1,fun p hit => h.stackImage p ⟨h.window p hit.1,x.2 p hit.2⟩⟩

theorem retained : Loaded (images s.pc) (framed s).mem := by
  rw [← h.lift_mem]
  exact (embed_main h.launch.replay).keeps_code h.loaded

theorem code (r : Image) : CodeGrants ((images s.pc).bytes r) ((images s.pc).address r) (framed s) := by
  obtain ⟨a,b⟩ := h.exec r
  rw [h.lift_mem] at b
  exact ⟨a,b⟩

theorem padded_clear (r : Image) :
    (work (localSP s) 992).Disjoint (fetchRegion s.pc r) := by
  have fit := (image_fits s.pc r).1
  have hit := regionSlice_inside _ (imageOffset r) (fetchRegion s.pc r).bytes
    h.imageRead.extent (by change _ ≤ 6536; omega)
  intro p pair
  refine h.stackImage p ⟨h.window p pair.1,hit p ?_⟩
  have member := pair.2
  unfold fetchRegion at member
  rw [image_address] at member
  exact member

theorem code_clear (r : Image) : ClearRange (localSP s) 992 ((images s.pc).address r)
    (byteLength ((images s.pc).bytes r)) := by
  intro i fit hit
  exact h.padded_clear r _ ⟨hit,caller_region_contains_offset _ (h.code_valid r) i
    (by change i < byteLength ((images s.pc).bytes r) + 2; omega)⟩

theorem mul_geometry : PointMul.RISCV64.Geometry (s.pc + 2592#64) := by
  have align : s.pc.toNat % 2 = 0 := (h.executable .main).align
  exact ⟨fun r => h.code_valid (.multiply (.add r)),fun r => h.code_valid (.multiply (.double r)),
    even_mask (by bv_omega), even_mask (by bv_omega)⟩

end Entry

theorem CallableEntry.exec {s : CPU} (c : CallableEntry s) (r : Image) :
    (framed s).mem.canExec (fetchRegion s.pc r).base (fetchRegion s.pc r).bytes = true := by
  rw [← c.geometry.lift_mem]
  apply (allPerm_true_iff _ _ _ _).mpr
  intro i hi
  rw [c.geometry.launch.replay.keeps_permissions]
  exact (allPerm_true_iff _ _ _ _).mp (c.fetch r) i hi

end Discv5.IDVerify.Supplier.RISCV64
