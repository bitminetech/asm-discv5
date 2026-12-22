import Proofs.Discv5IDVerifyRISCV64SupplierPermissions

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

structure Constants (base : Addr) (m : Memory) : Prop where
  table : SourceTable m (primePool base)
  half : (readLimbs m (primePool base + 432#64)).value = order / 2

namespace Entry
variable {s : CPU} (h : Entry s)
include h

theorem read_digest {p : Addr} (valid : (Region.mk p 32).Valid)
    (apart : (stack s).Disjoint ⟨p,32⟩) :
    digestAt (framed s).mem p = digestAt s.mem p := by
  apply digest_kept
  intro i
  exact framed_outside h.initial _ (fun hit =>
    apart _ ⟨h.frame_inside _ hit,caller_region_contains_offset _ valid i.val i.isLt⟩)

theorem grants (constants : Constants s.pc (framed s).mem) :
    Grants s.pc (localSP s) (request s) (framed s).mem := by
  let r := s.reg 12
  have valid (i : Nat) (fit : i + 32 ≤ 64) :
      (Region.mk (r + BitVec.ofNat 64 i) 32).Valid :=
    regionSlice_valid _ i 32 h.signatureValid fit
  have first : (Region.mk r 32).Valid := by simpa only [BitVec.add_zero] using valid 0 (by decide)
  have second := valid 32 (by decide)
  have clear (i : Nat) (fit : i + 32 ≤ 64) :
      (stack s).Disjoint ⟨r + BitVec.ofNat 64 i,32⟩ := fun p hit =>
    h.stackSignature p ⟨hit.1,regionSlice_inside _ i 32 h.signatureValid fit p hit.2⟩
  have c : (stack s).Disjoint ⟨r,32⟩ := by simpa only [BitVec.add_zero] using clear 0 (by decide)
  have d := clear 32 (by decide)
  have pool := h.image_slice 6072 464 (by decide) (by decide)
  have off : (stack s).Disjoint ⟨primePool s.pc,464⟩ :=
    fun p hit => h.stackImage p ⟨hit.1,pool.2 p hit.2⟩
  have byte (p : Addr) (read : s.mem.canRead p 1 = true) :
      (Access.read p .byte).permitted (framed s).mem = true := by
    rw [← h.lift_mem]
    simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h.read read
  refine ⟨⟨h.clear h.hashValid h.stackHash,h.clear first c,h.clear second d,
    h.clear pool.1.extent off,?_,?_,?_,constants.table,constants.half⟩,?_,?_,?_,?_⟩
  · exact congrArg _ (h.read_digest h.hashValid h.stackHash)
  · exact congrArg _ (h.read_digest first c)
  · exact congrArg _ (h.read_digest second d)
  · exact fun i hi => byte _ (h.hashRead _ (caller_region_contains_offset _ h.hashValid i hi))
  · exact fun i hi => byte _ (h.signatureRead _ (caller_region_contains_offset _ h.signatureValid i
      (by change i < 64; omega)))
  · intro i hi
    apply byte
    apply h.signatureRead
    change (signature s).Contains (r + BitVec.ofNat 64 32 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ h.signatureValid _ (by change 32 + i < 64; omega)
  · intro i aligned fit j
    rw [← h.lift_mem]
    change (Access.read (primePool s.pc + BitVec.ofNat 64 i + BitVec.ofNat 64 (8 * j.val)) .double).permitted _ = true
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact pool.1.window (i + 8 * j.val) (by omega) (by change _ ≤ 464; omega)

end Entry

end Discv5.IDVerify.Supplier.RISCV64
