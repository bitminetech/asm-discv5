import Proofs.Discv5IDVerifyARM64SupplierAccess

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
open Crypto.Secp256k1.Verify.ARM64 (Initial)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModPow.ARM64 (mask_aligned)

structure Geometry (t : State) : Prop where
  room : 1856 ≤ t.sp.toNat
  aligned : t.sp.toNat % 16 = 0
  space : Space (localSP t) 928
  key : (privateStack t).Disjoint (keyBuffer t)
  hash : (privateStack t).Disjoint (messageBuffer t)
  sig : (privateStack t).Disjoint (signatureBuffer t)
  out : (privateStack t).Disjoint (resultBuffer t)
  apartKey : (keyBuffer t).Disjoint (resultBuffer t)
  apartHash : (messageBuffer t).Disjoint (resultBuffer t)
  apartSig : (signatureBuffer t).Disjoint (resultBuffer t)

theorem geometry (entry : CallerEntry layout s) (regs : VerifyRegisters s t layout)
    (key : (output s).Disjoint (callerKey s))
    (sig : (output s).Disjoint (callerSignature s)) : Geometry t := by
  have v := entry.stackGrant.toReadable.valid
  have size := entry.stackSize
  have room : 1856 ≤ t.sp.toNat := by
    rw [regs.sp,BitVec.toNat_sub_of_le (by change 288 ≤ s.sp.toNat; omega)]
    change 1856 ≤ s.sp.toNat - 288
    omega
  have aligned : t.sp.toNat % 16 = 0 := by
    rw [regs.sp]
    exact stackRegion_aligned _ 288 entry.alignment (by decide) (by omega)
  have slot : Space (localSP t) 928 := by
    unfold localSP
    refine ⟨?_,?_,stackRegion_aligned _ 928 aligned (by decide) (by omega)⟩ <;>
      rw [BitVec.toNat_sub_of_le (by change 928 ≤ t.sp.toNat; omega)] <;>
      simp only [BitVec.toNat_ofNat] <;> omega
  have below {r : Region} (apart : (stack s).Disjoint r) :
      (privateStack t).Disjoint r := by
    rw [stack_window regs]
    exact fun p h => apart p ⟨regionSlice_inside _ _ _ v
      (by change 0 + 1856 ≤ 2144; decide) p h.1,h.2⟩
  have digest : messageBuffer t = regionSlice (stack s) 2016 32 := by
    rw [messageBuffer,regs.digest]
    exact digestWindow s
  have result : resultBuffer t = output s := by rw [resultBuffer,regs.output]; rfl
  have publicKey : keyBuffer t = callerKey s := by rw [keyBuffer,regs.key]; rfl
  have signature : signatureBuffer t = callerSignature s := by rw [signatureBuffer,regs.signature]; rfl
  have fits : 2016 + 32 ≤ (stack s).bytes := by change 2016 + 32 ≤ 2144; decide
  refine ⟨room,aligned,slot,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [publicKey]; exact below entry.keySeparate
  · rw [stack_window regs,digest]
    exact regionSlices_disjoint _ 0 1856 2016 32 v (by decide) fits
  · rw [signature]
    exact below (fun p h => entry.headerSeparate p ⟨h.1,
      regionSlice_inside _ 96 64 entry.headerGrant.valid (by change 96 + 64 ≤ 1064; decide) p h.2⟩)
  · rw [result]; exact below entry.outputSeparate
  · rw [result,publicKey]; exact fun p h => key p ⟨h.2,h.1⟩
  · rw [result,digest]
    exact fun p h => entry.outputSeparate p ⟨regionSlice_inside _ _ _ v fits p h.1,h.2⟩
  · rw [result,signature]; exact fun p h => sig p ⟨h.2,h.1⟩

theorem frame_window (t : State) : frame t = regionSlice (privateStack t) 928 928 := by
  unfold frame privateStack stackRegion regionSlice
  simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem Access.initial (a : Access t) (g : Geometry t) (pc : t.pc = base)
    (live : t.status = .Running) : Initial base t := by
  have r := a.workspace
  have v := r.toReadable.valid
  have fit : 928 + 928 ≤ (privateStack t).bytes := by change 928 + 928 ≤ 1856; decide
  have valid := regionSlice_valid _ _ _ v fit
  have inside := regionSlice_inside _ _ _ v fit
  refine ⟨pc,live,beq_iff_eq.mpr (mask_aligned _ g.aligned),?_,?_⟩
  · rw [frame_window]
    exact ⟨valid,fun p hp => r.bytes p (inside p hp)⟩
  · rw [frame_window]
    exact ⟨valid,fun p hp => r.writes p (inside p hp)⟩

theorem Access.frame_in (a : Access t) : Within (frame t) (privateStack t) := by
  rw [frame_window]
  exact regionSlice_inside _ _ _ a.workspace.toReadable.valid (by change 928 + 928 ≤ 1856; decide)

theorem Access.work_in (a : Access t) : Within (work (localSP t) 928) (privateStack t) := by
  have eq : work (localSP t) 928 = regionSlice (privateStack t) 0 1760 := by
    unfold work localSP privateStack stackRegion regionSlice
    rw [BitVec.sub_sub,BitVec.add_zero]
    rfl
  rw [eq]
  exact regionSlice_inside _ _ _ a.workspace.toReadable.valid (by change 0 + 1760 ≤ 1856; decide)

end Discv5.IDVerify.Supplier.ARM64
