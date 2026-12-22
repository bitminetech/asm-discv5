import Proofs.Discv5IDVerifyRISCV64SupplierGeometry
import Proofs.Discv5IDVerifyRISCV64SupplierReplay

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

namespace Entry
variable {s : CPU} (h : Entry s)
include h

theorem lift_mem : (liftStart s).mem = (framed s).mem :=
  h.launch.called.memory.trans (pointed_effect h.initial).memory

theorem read {p : Addr} (grant : s.mem.canRead p 1 = true) :
    (liftStart s).mem.canRead p 1 = true := by
  have a : (Access.read p .byte).permitted s.mem = true := by
    simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using grant
  simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h.launch.replay.keeps_access _ a

theorem write {p : Addr} (grant : s.mem.canWrite p 1 = true) :
    (liftStart s).mem.canWrite p 1 = true := by
  have a : (Access.write p .byte).permitted s.mem = true := by
    simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using grant
  simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h.launch.replay.keeps_access _ a

theorem stack_slice (i n : Nat) (aligned : i % 8 = 0) (fit : i + n ≤ 1936) :
    let r := regionSlice (stack s) i n
    ModPow.RISCV64.Readable (liftStart s).mem r ∧
    ModPow.RISCV64.Writable (liftStart s).mem r ∧ Within r (stack s) := by
  have v := regionSlice_valid _ i n h.stackRead.extent fit
  have w := regionSlice_inside _ i n h.stackRead.extent fit
  have a : (regionSlice (stack s) i n).base.toNat % 8 = 0 := by
    have base := h.stackRead.aligned
    simp only [regionSlice,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  exact ⟨⟨v,a,fun p hit => h.read (h.stackRead.bytes _ (w p hit))⟩,
    ⟨v,a,fun p hit => h.write (h.stackWrite.bytes _ (w p hit))⟩,w⟩

theorem image_slice (i n : Nat) (aligned : i % 8 = 0) (fit : i + n ≤ 6536) :
    let r := regionSlice (linked s) i n
    ModPow.RISCV64.Readable (liftStart s).mem r ∧ Within r (linked s) := by
  have v := regionSlice_valid _ i n h.imageRead.extent fit
  have w := regionSlice_inside _ i n h.imageRead.extent fit
  have a : (regionSlice (linked s) i n).base.toNat % 8 = 0 := by
    have base := h.imageRead.aligned
    simp only [regionSlice,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  exact ⟨⟨v,a,fun p hit => h.read (h.imageRead.bytes _ (w p hit))⟩,w⟩

theorem code_valid (r : Image) : (fetchRegion s.pc r).Valid := by
  have fit := (image_fits s.pc r).1
  have h' := regionSlice_valid _ (imageOffset r) (fetchRegion s.pc r).bytes
    h.imageRead.extent (by change _ ≤ 6536; omega)
  unfold fetchRegion
  rw [image_address]
  exact h'

theorem exec (r : Image) :
    CodeGrants ((images s.pc).bytes r) ((images s.pc).address r) (liftStart s) :=
  (embed_main h.launch.replay).keeps_exec (r := r) (h.executable r)

theorem loaded_lift : Loaded (LiftX.RISCV64.imagesAt (liftBase s.pc)) (liftStart s).mem :=
  (images_loaded ((embed_main h.launch.replay).keeps_code h.loaded)).lift

theorem image_saved (p : Addr) (hit : (linked s).Contains p) :
    (framed s).mem.cells p = s.mem.cells p :=
  framed_outside h.initial p (fun x => h.stackImage p ⟨h.frame_inside p x,hit⟩)

end Entry
end Discv5.IDVerify.Supplier.RISCV64
