import ImportedProofs.Secp256k1Sign.IssueX86_64

namespace Discv5.IDSign.X86_64
open X86
open Crypto.ARM64.Imported
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.Secp256k1.Sign (Within Space work OutputArea)
open Crypto.Secp256k1.Sign.X86_64 (frame privateStack localBase messageBuffer resultBuffer
  input CallerLayout borrowScope spills_base returnSlot linkedText primePool)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

/-- Excludes the eight-byte incoming return address. -/
def stack (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 2240

def signAddress (base : Val) (layout : LinkLayout) := base + BitVec.ofInt 64 (signOffset layout)

structure Buffers (s : Cpu) : Prop where
  stackSize : 2240 ≤ (s.regs.get .rsp).toNat
  alignment : (s.regs.get .rsp).toNat % 16 = 8
  keyValid : (callerKey s).Valid
  keyAligned : (s.regs.get .rdi).toNat % 8 = 0
  outputValid : (output s).Valid
  outputAligned : (s.regs.get .r8).toNat % 8 = 0
  keySeparate : (stack s).Disjoint (callerKey s)
  outputSeparate : (stack s).Disjoint (output s)
  apart : (callerKey s).Disjoint (output s)

theorem Buffers.valid {s} (h : Buffers s) : (stack s).Valid :=
  stackRegion_valid _ _ h.stackSize

structure Site (layout : LinkLayout) (s child : Cpu) : Prop where
  entry : Buffers s
  start : child.rip = signAddress s.rip layout
  live : child.ms = none
  sp : child.regs.get .rsp = s.regs.get .rsp - 256#64
  key : child.regs.get .rdi = s.regs.get .rdi
  hash : child.regs.get .rsi = s.regs.get .rsp - 88#64
  destination : child.regs.get .rdx = s.regs.get .r8
  link : child.mem.readSize .q (child.regs.get .rsp) = s.rip + 142#64

variable {layout : LinkLayout} {s child : Cpu}

theorem Issued.site {prior : Cpu} (h : Issued layout s.rip prior (inputs s) child)
    (entry : Buffers s)
    (sp : prior.regs.get .rsp = s.regs.get .rsp - 248#64)
    (key : prior.regs.get .rbx = s.regs.get .rdi)
    (out : prior.regs.get .r15 = s.regs.get .r8) : Site layout s child := by
  refine ⟨entry,h.pc,h.live,?_,h.key.trans key,?_,h.output.trans out,h.link⟩
  · rw [h.stack, sp, BitVec.sub_sub]; rfl
  · rw [h.digest, sp]; bv_omega

namespace Site
variable (h : Site layout s child)
include h

theorem private_window : privateStack child = regionSlice (stack s) 0 1984 := by
  simp only [privateStack, stack, regionSlice, stackRegion, h.sp]
  congr 1
  bv_omega

theorem frame_window : frame child = regionSlice (stack s) 920 1064 := by
  simp only [frame, stack, regionSlice, stackRegion, h.sp]
  congr 1
  bv_omega

theorem work_window : work (localBase child) 920 = regionSlice (stack s) 0 1920 := by
  simp only [work, localBase, stack, regionSlice, stackRegion, h.sp]
  congr 1
  bv_omega

theorem digest_window : messageBuffer child = regionSlice (stack s) 2152 32 := by
  simp only [messageBuffer, stack, regionSlice, stackRegion, h.hash]
  congr 1
  bv_omega

theorem return_window : returnSlot child = regionSlice (stack s) 1984 8 := by
  simp only [returnSlot, stack, regionSlice, stackRegion, h.sp]
  congr 1
  bv_omega

theorem frame_inside : Within (frame child) (stack s) := by
  rw [h.frame_window]
  exact regionSlice_inside _ _ _ h.entry.valid (by change 920 + 1064 ≤ 2240; decide)

theorem work_inside : Within (work (localBase child) 920) (stack s) := by
  rw [h.work_window]
  exact regionSlice_inside _ _ _ h.entry.valid (by change 0 + 1920 ≤ 2240; decide)

theorem digest_inside : Within (messageBuffer child) (stack s) := by
  rw [h.digest_window]
  exact regionSlice_inside _ _ _ h.entry.valid (by change 2152 + 32 ≤ 2240; decide)

theorem digest_valid : (messageBuffer child).Valid := by
  rw [h.digest_window]
  exact regionSlice_valid _ _ _ h.entry.valid (by change 2152 + 32 ≤ 2240; decide)

theorem output_eq : resultBuffer child = output s := by
  rw [resultBuffer, h.destination]; rfl

theorem key_eq : input child = callerKey s := by
  rw [input, h.key]; rfl

theorem area : OutputArea (localBase child) (child.regs.get .rdx) 920 := by
  have low := h.entry.stackSize
  have aligned := h.entry.alignment
  rw [h.destination]
  refine ⟨?_, ?_, h.entry.outputValid⟩
  · constructor <;> unfold localBase <;> rw [h.sp] <;> bv_omega
  · intro i hi hit
    exact h.entry.outputSeparate _ ⟨h.work_inside _ hit,
      caller_region_contains_offset _ h.entry.outputValid i hi⟩

theorem caller : CallerLayout child := by
  have valid := h.entry.valid
  have low := h.entry.stackSize
  refine ⟨h.digest_valid, ?_, ?_, ?_, ?_, ?_⟩
  · change (frame child).Disjoint (messageBuffer child)
    rw [h.frame_window, h.digest_window]
    exact regionSlices_disjoint _ _ _ _ _ valid (by decide) (by change 2152 + 32 ≤ 2240; decide)
  · intro j hj
    rw [h.destination]
    apply caller_outside_delta _ h.entry.outputValid
    intro hit
    refine h.entry.outputSeparate _ ⟨?_,hit⟩
    rw [spills_base,h.sp]
    simp only [stack, stackRegion, Region.Contains]
    bv_omega
  · intro j hj hit
    rw [h.destination] at hit
    exact h.entry.outputSeparate _ ⟨h.frame_inside _ hit,
      caller_region_contains_offset _ h.entry.outputValid j hj⟩
  · rw [h.sp]; bv_omega
  · rw [h.sp]; bv_omega

end Site
end Discv5.IDSign.X86_64
