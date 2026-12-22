import Proofs.Discv5IDVerifyRISCV64SupplierPoint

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

open Crypto.Secp256k1.Verify (scalarSite scalarAt operation)
open Crypto.Secp256k1.Verify.RISCV64 (DecodeStart)

private theorem product_addr (base : Addr) :
    (images base).address (.multiply (.add (.field .mul))) = base + 4464#64 := by
  rw [image_address]
  rfl

theorem CallableEntry.scalar {s : CPU} (c : CallableEntry s) (d : Tables s.pc (framed s).mem) :
    ScalarContext s.pc (localSP s) (s.pc + 6176#64) (framed s) := by
  have h := c.geometry
  have a := h.pool_read 6176 104 (by decide) (by decide)
  have b := h.pool_read 6472 32 (by decide) (by decide)
  have site : ∀ k : Fin 8, (scalarAt k).right ≠ none →
      Verify.RISCV64.destination (operation (scalarSite k)) = 4464#64 := by decide +kernel
  refine ⟨c.point d,⟨⟨h.space,a.1.extent,a.2,a.1.aligned⟩,d.orderAt,d.orderOne,
    b.1.extent,b.2,b.1.aligned,d.orderPower⟩,
    ⟨a.1.extent,a.1.bytes⟩,⟨b.1.extent,b.1.bytes⟩,?_,?_,?_⟩
  all_goals
    intro j active
    rw [site j active, ← product_addr]
  · exact h.retained.bytes (.multiply (.add (.field .mul)))
  · exact h.code (.multiply (.add (.field .mul)))
  · exact h.code_clear (.multiply (.add (.field .mul)))

theorem Entry.saved_clear {s : CPU} (h : Entry s) :
    ClearRange (localSP s) 992 (s.reg 2 - 112#64) 104 := by
  intro i bound
  have room := h.room
  simp only [work,localSP,Region.Contains]
  bv_omega

theorem Entry.saved_outside {s : CPU} (h : Entry s) (i : Nat) (bound : i < 104) :
    8 ≤ ((s.reg 2 - 112#64) + BitVec.ofNat 64 i - s.reg 13).toNat := by
  apply caller_outside_delta _ h.outputWrite.extent
  intro hit
  apply h.stackOutput _ ⟨?_,hit⟩
  have room := h.room
  simp only [stack,stackRegion,Region.Contains]
  bv_omega

theorem CallableEntry.enter {s : CPU} (c : CallableEntry s) (d : Tables s.pc (framed s).mem) :
    Invocation s.pc s := by
  have h := c.geometry
  have child : LiftTable (liftBase s.pc) (liftStart s).mem := h.lift_mem.symm ▸ d.lift
  have decode : DecodeStart s.pc s :=
    ⟨h.launch,h.space,h.inputValid,h.frame_inside.away h.stackInput,
      h.window.away h.stackInput,c.lift_entry child⟩
  refine ⟨decode,⟨h.room,by have := (s.reg 2).isLt; omega⟩,
    ⟨h.hashValid,h.hashRead⟩,⟨h.signatureValid,h.signatureRead⟩,
    ⟨h.outputWrite.extent,h.outputWrite.bytes⟩,h.outputWrite.aligned,
    fun p hit => h.outputInput p hit.symm,fun p hit => h.outputHash p hit.symm,
    fun p hit => h.outputSignature p hit.symm,
    h.frame_inside.away h.stackHash,h.frame_inside.away h.stackSignature,
    h.frame_inside.away h.stackOutput,h.window.away h.stackOutput,
    c.scalar d,h.grants d.constants,h.saved_clear,h.saved_outside,?_⟩
  have write := h.outputWrite.window (s := s) 0 (by decide) (by change 0 + 8 ≤ 8; decide)
  change (Access.write (s.reg 13 + 0#64) .double).permitted s.mem = true at write
  rw [BitVec.add_zero] at write
  rw [← h.lift_mem]
  exact h.launch.replay.keeps_access _ write

end Discv5.IDVerify.Supplier.RISCV64
