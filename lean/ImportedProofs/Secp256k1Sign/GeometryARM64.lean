import ImportedProofs.Secp256k1Sign.PreparedARM64

namespace Discv5.IDSign.ARM64
open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.Secp256k1.Sign (Within Space work OutputArea)
open Crypto.Secp256k1.Sign.ARM64 (frame privateStack localBase messageBuffer resultBuffer
  input CallerLayout borrowScope)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

set_option maxHeartbeats 3000000
set_option maxRecDepth 25000

structure Site (layout : LinkLayout) (s child : State) : Prop where
  entry : CallerEntry layout s
  start : child.pc = signAddress s.pc layout
  live : child.status = .Running
  sp : child.sp = s.sp - 288#64
  key : child.readReg64 .x0 = s.readReg64 .x0
  hash : child.readReg64 .x1 = (digestBuffer s).base
  destination : child.readReg64 .x2 = s.readReg64 .x4
  permissions : ∀ p, child.mem.perm p = s.mem.perm p
  readable : ∀ p n, s.mem.canRead p n = true → child.mem.canRead p n = true
  outside : ∀ p, ¬ (stack s).Contains p → child.mem.cells p = s.mem.cells p

variable {layout : LinkLayout} {s child : State}

theorem Hashed.site {out : State} (h : Hashed s out) (entry : CallerEntry layout s)
    (call : Dispatched layout s.pc out child) : Site layout s child := by
  refine ⟨entry, call.pc, call.live.trans h.live, call.stack.trans h.sp, call.key.trans h.key,
    ?_, call.output.trans h.output, ?_, ?_, ?_⟩
  · rw [call.digest, h.sp]; rfl
  · rw [call.memory]; exact h.permissions
  · rw [call.memory]; exact h.readable
  · rw [call.memory]; exact h.outside

namespace Site
variable (h : Site layout s child)
include h

theorem private_window : privateStack child = regionSlice (stack s) 0 2032 := by
  simp only [privateStack, stack, regionSlice, stackRegion, h.sp]
  congr 1
  bv_omega

theorem frame_window : frame child = regionSlice (stack s) 928 1104 := by
  simp only [frame, stack, regionSlice, stackRegion, h.sp]
  congr 1
  bv_omega

theorem work_window : work (localBase child) 928 = regionSlice (stack s) 0 1928 := by
  simp only [work, localBase, stack, regionSlice, stackRegion, h.sp]
  congr 1
  bv_omega

theorem digest_window : messageBuffer child = regionSlice (stack s) 2192 32 := by
  rw [messageBuffer, h.hash, ← digestWindow]
  rfl

theorem frame_inside : Within (frame child) (stack s) := by
  rw [h.frame_window]
  exact regionSlice_inside _ _ _ h.entry.stackGrant.valid (by change 928 + 1104 ≤ 2320; decide)

theorem work_inside : Within (work (localBase child) 928) (stack s) := by
  rw [h.work_window]
  exact regionSlice_inside _ _ _ h.entry.stackGrant.valid (by change 0 + 1928 ≤ 2320; decide)

theorem digest_inside : Within (messageBuffer child) (stack s) := by
  rw [h.digest_window]
  exact regionSlice_inside _ _ _ h.entry.stackGrant.valid (by change 2192 + 32 ≤ 2320; decide)

theorem digest_valid : (messageBuffer child).Valid := by
  rw [h.digest_window]
  exact regionSlice_valid _ _ _ h.entry.stackGrant.valid (by change 2192 + 32 ≤ 2320; decide)

theorem output_eq : resultBuffer child = output s := by
  rw [resultBuffer, h.destination]; rfl

theorem key_eq : input child = callerKey s := by
  rw [input, h.key]; rfl

theorem aligned : child.sp.toNat % 16 = 0 := by
  rw [h.sp]
  exact Crypto.HMACSHA256.stackRegion_aligned s.sp 288 h.entry.alignment
    (by decide) (Nat.le_trans (by decide) h.entry.stackSize)

theorem area : OutputArea (localBase child) (child.readReg64 .x2) 928 := by
  have low := h.entry.stackSize
  have aligned := h.aligned
  have eq := h.sp
  rw [h.destination]
  refine ⟨?_, ?_, h.entry.outputGrant.valid⟩
  · constructor <;> unfold localBase <;> bv_omega
  · intro i hi hit
    exact h.entry.outputSeparate _ ⟨h.work_inside _ hit,
      caller_region_contains_offset _ h.entry.outputGrant.valid i hi⟩

theorem caller : CallerLayout child := by
  have valid := h.entry.stackGrant.valid
  refine ⟨h.digest_valid, ?_, ?_, ?_, ?_⟩
  · change (frame child).Disjoint (messageBuffer child)
    rw [h.frame_window, h.digest_window]
    exact regionSlices_disjoint _ _ _ _ _ valid (by decide) (by change 2192 + 32 ≤ 2320; decide)
  · intro j hj
    rw [h.destination]
    apply caller_outside_delta _ h.entry.outputGrant.valid
    intro hit
    refine h.entry.outputSeparate _ ⟨?_,hit⟩
    rw [h.sp]
    have low := h.entry.stackSize
    simp only [stack, stackRegion, Region.Contains]
    bv_omega
  · intro j hj hit
    rw [h.destination] at hit
    exact h.entry.outputSeparate _ ⟨h.frame_inside _ hit,
      caller_region_contains_offset _ h.entry.outputGrant.valid j hj⟩
  · have low := h.entry.stackSize
    rw [h.sp]; bv_omega

theorem protected_bytes (p : Address)
    (seen : (borrowScope false .linux (signAddress s.pc layout) child).protected p) :
    (callScope layout s).protected p := by
  rcases seen with ((text | pool | key | digest) | scratch | result)
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl (.inl text)))))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl (.inr pool)))))))
  · rw [h.key_eq] at key
    exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl key))))))))
  · exact .inr (.inl (h.digest_inside p digest))
  · rw [h.private_window] at scratch
    exact .inr (.inl (regionSlice_inside _ 0 2032 h.entry.stackGrant.valid
      (by change 0 + 2032 ≤ 2320; decide) p scratch))
  · rw [h.output_eq] at result
    exact .inr (.inr result)

theorem loan {c : Nested false .linux (signAddress s.pc layout)}
    (atSite : c.cpu = child) (scope : ScopedPermissions (callScope layout s) s.mem) :
    Loan c (callScope layout s) := by
  constructor
  · rw [atSite]
    exact h.protected_bytes
  · rw [atSite]
    exact scope.transport h.permissions

end Site
end Discv5.IDSign.ARM64
