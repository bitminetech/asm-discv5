import Proofs.Discv5IDVerifyARM64SupplierGeometry

namespace Discv5.IDVerify.Supplier.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned regionSlice regionSlice_valid regionSlice_inside
  regionSlices_disjoint)
open Crypto.Secp256k1.Verify.ARM64 (privateStack borrowScope frame keyBuffer messageBuffer
  signatureBuffer resultBuffer localSP)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Discv5.IDVerify.ARM64
open Discv5.MessageDecrypt.ARM64 (viewMemory viewMemory_readable viewMemory_writable)
open Discv5.Imported

set_option maxRecDepth 32000
set_option maxHeartbeats 3600000

variable {layout : LinkLayout} {s t u : State} {base : Addr}

open Crypto.Secp256k1.Verify (Space work ClearRange Within)
open Crypto.Secp256k1.Verify.ARM64 (Initial framed framed_effect)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_write)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canWrite)

theorem Geometry.spills_clear (g : Geometry t) :
    ClearRange (localSP t) 928 (t.sp - 96#64) 96 := by
  intro i hi hit
  have upper := ((g.space.work_eq _).mp hit).2
  have h := g.room
  unfold localSP at upper
  bv_omega

theorem Geometry.spills_out (g : Geometry t) (a : Access t) (j : Nat) (hj : j < 96) :
    8 ≤ ((t.sp - 96#64) + BitVec.ofNat 64 j - t.readReg64 .x3).toNat := by
  have fit : 1760 + 96 ≤ (privateStack t).bytes := by change 1760 + 96 ≤ 1856; decide
  have v := a.workspace.toReadable.valid
  have slice := regionSlice_valid _ _ _ v fit
  have atByte := regionSlice_inside _ _ _ v fit _
    (caller_region_contains_offset _ slice j hj)
  have baseEq : (regionSlice (privateStack t) 1760 96).base = t.sp - 96#64 := by
    unfold regionSlice privateStack stackRegion
    bv_omega
  rw [baseEq] at atByte
  exact caller_outside_delta _ a.result.toReadable.valid _
    (fun hit => g.out _ ⟨atByte,hit⟩)

theorem Access.writable (a : Access t) (c : Initial base t) :
    (framed t).mem.canWrite (t.readReg64 .x3) 8 = true := by
  have result := caller_region_write _ _ a.result.toReadable.valid a.result.writes 0 8
    (by change 0 + 8 ≤ 8; decide)
  rw [(framed_effect c).memory,frameMem,writeWords_canWrite]
  simpa only [resultBuffer,BitVec.add_zero] using result

theorem Access.invocation (a : Access t) (g : Geometry t) (c : Initial base t)
    (outAligned : (t.readReg64 .x3).toNat % 8 = 0)
    (code : (Crypto.Secp256k1.Verify.ARM64.program base ()).CodeLoaded t.mem)
    (child : Crypto.Secp256k1.LiftX.ARM64.Invocation
      (Crypto.Secp256k1.Verify.ARM64.liftBase base) (Crypto.Secp256k1.Verify.ARM64.liftStart t))
    (ctx : Crypto.Secp256k1.Verify.ARM64.ScalarContext base (localSP t) (base + 4792#64) (framed t))
    (data : Crypto.Secp256k1.Verify.ARM64.Grants base (localSP t)
      (Crypto.Secp256k1.Verify.ARM64.request t) (framed t).mem) :
    Invocation base t :=
  ⟨⟨⟨c,code⟩,g.space,a.key.valid,a.frame_in.away g.key,a.work_in.away g.key,child⟩,
    ⟨g.room,by omega⟩,⟨a.hash.valid,a.hash.bytes⟩,⟨a.sig.valid,a.sig.bytes⟩,
    ⟨a.result.toReadable.valid,a.result.writes⟩,outAligned,g.apartKey,g.apartHash,g.apartSig,
    a.frame_in.away g.hash,a.frame_in.away g.sig,a.frame_in.away g.out,a.work_in.away g.out,
    ctx,data,g.spills_clear,g.spills_out a,a.writable c⟩

end Discv5.IDVerify.Supplier.ARM64
