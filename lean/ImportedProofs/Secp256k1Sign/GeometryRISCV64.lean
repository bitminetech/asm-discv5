import ImportedProofs.Secp256k1Sign.PreparedRISCV64

namespace Discv5.IDSign.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.Secp256k1.Sign (Within Space work OutputArea)
open Crypto.Secp256k1.Sign.RISCV64 (frame privateStack localBase messageBuffer resultBuffer input CallerLayout)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Discv5.Reseed.RISCV64 (SamePermission)
set_option maxHeartbeats 4200000
set_option maxRecDepth 30000

def signAddress (linked : LinkLayout) := linkedAddress linked + targetOffset linked

structure Buffers (s : CPU) : Prop where
  stackSize : 2416 ≤ (s.reg 2).toNat
  alignment : (s.reg 2).toNat % 16 = 0
  stackRead : Readable s.mem (stack s)
  stackWrite : Writable s.mem (stack s)
  keyRead : Readable s.mem (callerKey s)
  outputWrite : Writable s.mem (output s)
  keyAligned : (s.reg 10).toNat % 8 = 0
  outputAligned : (s.reg 14).toNat % 8 = 0
  keySeparate : (stack s).Disjoint (callerKey s)
  outputSeparate : (stack s).Disjoint (output s)
  apart : (callerKey s).Disjoint (output s)

structure Site (layout : LinkLayout) (s child : CPU) : Prop where
  entry : Buffers s
  start : child.pc = signAddress layout
  link : child.reg 1 = linkedAddress layout + 0x68#64
  sp : child.reg 2 = s.reg 2 - 304#64
  key : child.reg 10 = s.reg 10
  hash : child.reg 11 = frameSP s + 272#64
  destination : child.reg 12 = s.reg 14
  permissions : SamePermission s child

variable {layout : LinkLayout} {s child : CPU}

theorem site {prior : CPU} (entry : Buffers s)
    (pc : prior.pc = linkedAddress layout + 0x5e#64)
    (stack : prior.reg 2 = frameSP s) (key : prior.reg 9 = s.reg 10)
    (output : prior.reg 22 = s.reg 14) (perm : SamePermission s prior) :
    Site layout s (entryStateAt layout (linkedAddress layout) (prepared prior)) := by
  obtain ⟨_,start,link,sp,k,dst,out,mem⟩ := dispatch layout (linkedAddress layout) prior pc
  refine ⟨entry,start,link,sp.trans stack,k.trans key,?_,out.trans output,?_⟩
  · rw [dst,stack]
  · intro p; rw [mem]; exact perm p

namespace Site
variable (h : Site layout s child)
include h

theorem private_window : privateStack child = regionSlice (stack s) 0 2112 := by
  simp only [privateStack, stack, regionSlice, stackRegion, h.sp]
  congr 1
  bv_omega

theorem frame_window : frame child = regionSlice (stack s) 992 1120 := by
  simp only [frame, stack, regionSlice, stackRegion, h.sp]
  congr 1
  bv_omega

theorem work_window : work (localBase child) 992 = regionSlice (stack s) 0 1992 := by
  simp only [work, localBase, stack, regionSlice, stackRegion, h.sp]
  congr 1
  bv_omega

theorem digest_window : messageBuffer child = regionSlice (stack s) 2384 32 := by
  simp only [messageBuffer, h.hash, frameSP, stack, regionSlice, stackRegion]
  congr 1
  bv_omega

theorem frame_inside : Within (frame child) (stack s) := by
  rw [h.frame_window]
  exact regionSlice_inside _ _ _ h.entry.stackRead.valid (by change 992 + 1120 ≤ 2416; decide)

theorem work_inside : Within (work (localBase child) 992) (stack s) := by
  rw [h.work_window]
  exact regionSlice_inside _ _ _ h.entry.stackRead.valid (by change 0 + 1992 ≤ 2416; decide)

theorem digest_inside : Within (messageBuffer child) (stack s) := by
  rw [h.digest_window]
  exact regionSlice_inside _ _ _ h.entry.stackRead.valid (by change 2384 + 32 ≤ 2416; decide)

theorem digest_valid : (messageBuffer child).Valid := by
  rw [h.digest_window]
  exact regionSlice_valid _ _ _ h.entry.stackRead.valid (by change 2384 + 32 ≤ 2416; decide)

theorem output_eq : resultBuffer child = output s := by
  rw [resultBuffer, h.destination]; rfl

theorem key_eq : input child = callerKey s := by
  rw [input, h.key]; rfl

theorem aligned : (child.reg 2).toNat % 16 = 0 := by
  rw [h.sp]
  exact Crypto.HMACSHA256.stackRegion_aligned (s.reg 2) 304 h.entry.alignment
    (by decide) (Nat.le_trans (by decide) h.entry.stackSize)

theorem area : OutputArea (localBase child) (child.reg 12) 992 := by
  have low := h.entry.stackSize
  have aligned := h.aligned
  have eq := h.sp
  rw [h.destination]
  refine ⟨?_, ?_, h.entry.outputWrite.valid⟩
  · constructor <;> unfold localBase <;> bv_omega
  · intro i hi hit
    exact h.entry.outputSeparate _ ⟨h.work_inside _ hit,
      caller_region_contains_offset _ h.entry.outputWrite.valid i hi⟩

theorem caller : CallerLayout child := by
  have valid := h.entry.stackRead.valid
  refine ⟨h.digest_valid, ?_, ?_, ?_, ?_⟩
  · change (frame child).Disjoint (messageBuffer child)
    rw [h.frame_window, h.digest_window]
    exact regionSlices_disjoint _ _ _ _ _ valid (by decide) (by change 2384 + 32 ≤ 2416; decide)
  · intro j hj
    rw [h.destination]
    apply caller_outside_delta _ h.entry.outputWrite.valid
    intro hit
    refine h.entry.outputSeparate _ ⟨?_,hit⟩
    rw [h.sp]
    have low := h.entry.stackSize
    simp only [stack, stackRegion, Region.Contains]
    bv_omega
  · intro j hj hit
    rw [h.destination] at hit
    exact h.entry.outputSeparate _ ⟨h.frame_inside _ hit,
      caller_region_contains_offset _ h.entry.outputWrite.valid j hj⟩
  · have low := h.entry.stackSize
    rw [h.sp]; bv_omega

end Site
end Discv5.IDSign.RISCV64
