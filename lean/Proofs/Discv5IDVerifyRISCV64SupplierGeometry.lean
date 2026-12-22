import Proofs.Discv5IDVerifyRISCV64SupplierAccess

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

theorem space : Space (localSP s) 992 := by
  have room := h.room
  have alignment := h.aligned
  unfold localSP
  constructor <;> bv_omega

theorem window : Within (work (localSP s) 992) (stack s) := by
  intro p hit
  have room := h.room
  simp only [work,localSP,stack,stackRegion,Region.Contains] at hit ⊢
  bv_omega

theorem clear {p : Addr} {n : Nat} (valid : (Region.mk p n).Valid)
    (apart : (stack s).Disjoint ⟨p,n⟩) : ClearRange (localSP s) 992 p n :=
  fun i fit hit => apart _ ⟨h.window _ hit,caller_region_contains_offset _ valid i fit⟩

omit h in
theorem frame_window : frame s = regionSlice (stack s) 992 944 := by
  simp only [frame,stack,stackRegion,regionSlice]
  congr 1
  bv_omega

theorem frame_inside : Within (frame s) (stack s) := by
  rw [frame_window]
  exact regionSlice_inside _ _ _ h.stackRead.extent (by change 992 + 944 ≤ 1936; decide)

theorem initial : Initial s.pc s := by
  have valid : (frame s).Valid := by
    rw [frame_window]
    exact regionSlice_valid _ _ _ h.stackRead.extent (by change 992 + 944 ≤ 1936; decide)
  refine ⟨rfl,⟨valid,fun p hp => h.stackRead.bytes _ (h.frame_inside p hp)⟩,
    ⟨valid,fun p hp => h.stackWrite.bytes _ (h.frame_inside p hp)⟩,?_⟩
  have even := h.linkEven
  generalize s.reg 1 = x at even ⊢
  ext i hi
  rw [BitVec.getElem_and, BitVec.getElem_not]
  cases i with
  | zero => simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, even]
  | succ i => simp

theorem launch : Launch s.pc s := by
  refine ⟨h.initial,(images_loaded h.loaded).parent,h.executable .main,?_⟩
  exact Nat.dvd_iff_mod_eq_zero.mp (dvd_trans (by decide : 8 ∣ 16)
    (Nat.dvd_of_mod_eq_zero h.space.aligned))

theorem liftStack : stackBuffer (liftStart s) = regionSlice (stack s) 448 544 := by
  rw [stackBuffer,h.launch.sp]
  simp only [localSP,stack,stackRegion,regionSlice]
  congr 1
  bv_omega

theorem liftOutput : outputBuffer (liftStart s) = regionSlice (stack s) 992 96 := by
  rw [h.launch.output]
  simp only [localSP,slotAt,stack,stackRegion,regionSlice]
  congr 1
  bv_omega

end Entry
end Discv5.IDVerify.Supplier.RISCV64
