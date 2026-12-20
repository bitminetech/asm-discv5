import ImportedProofs.Secp256k1Sign.MountedARM64

namespace Discv5.IDSign.ARM64
open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region Authority)
open Crypto.Secp256k1.Sign.ARM64 (Initial Invocation Front orderPool primePool input
  messageBuffer resultBuffer frame)
open Crypto.P256.ModPow.ARM64 (mask_aligned)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Discv5.IDVerify.ARM64 (BoundedTrace)

set_option maxRecDepth 28000
set_option maxHeartbeats 4800000

structure Buffers (s : State) : Prop where
  key : (s.readReg64 .x0).toNat % 8 = 0
  destination : (s.readReg64 .x4).toNat % 8 = 0
  separate : (callerKey s).Disjoint (output s)

variable {layout : LinkLayout} {s child : State} {a : Authority}

theorem order_slice (base : Address) : orderPool base = regionSlice (literals base) 104 32 := by
  simp only [orderPool, regionSlice, literals, primePool, BitVec.add_assoc]
  rfl

namespace Site
variable (h : Site layout s child)
include h

theorem initial (assets : SignImages s (signAddress s.pc layout) a) :
    Initial (signAddress s.pc layout) child := by
  let base := signAddress s.pc layout
  have valid := h.entry.stackGrant.valid
  have localValid : (frame child).Valid := by
    rw [h.frame_window]
    exact regionSlice_valid _ _ _ valid (by change 928 + 1104 ≤ 2320; decide)
  have table : (orderPool base).Valid := by
    rw [order_slice]
    exact regionSlice_valid _ _ _ assets.table.valid (by change 104 + 32 ≤ 464; decide)
  have sub (p : Address) (hp : (orderPool base).Contains p) : (literals base).Contains p := by
    rw [order_slice] at hp
    exact regionSlice_inside _ 104 32 assets.table.valid (by change 104 + 32 ≤ 464; decide) p hp
  refine ⟨h.start, h.live, beq_iff_eq.mpr (mask_aligned _ h.aligned), ?_, ⟨localValid, ?_⟩,
    ⟨localValid, ?_⟩, ⟨table, ?_⟩, ?_, ?_, ?_⟩
  · rw [h.key_eq]
    exact ⟨h.entry.keyGrant.valid, fun p hp => h.readable p 1 (h.entry.keyGrant.bytes p hp)⟩
  · exact fun p hp => h.readable p 1 (h.entry.stackGrant.bytes p (h.frame_inside _ hp))
  · exact fun p hp => memoryCanWrite h.permissions (h.entry.stackGrant.writes p (h.frame_inside _ hp))
  · exact fun p hp => h.readable p 1 (assets.table.bytes p (sub p hp))
  · rw [h.key_eq]
    exact h.frame_inside.away h.entry.keySeparate
  · exact fun p hits => assets.separate p ⟨h.frame_inside _ hits.1, sub p hits.2⟩
  · have order : (orderPool base).base = primePool base + 104#64 := by
      simp only [orderPool, primePool, BitVec.add_assoc]
      rfl
    rw [order]
    exact (h.constant assets 104 (by decide)).trans assets.order

theorem front (assets : SignImages s (signAddress s.pc layout) a) :
    Front false .linux (signAddress s.pc layout) a child := by
  refine ⟨h.initial assets, ?_, h.caller⟩
  apply Discv5.Hash.ARM64.native_image_preserved assets.code
  intro i hi
  apply h.outside
  intro inside
  let code := Crypto.Secp256k1.Sign.ARM64.program .linux (signAddress s.pc layout) ()
  exact assets.away _ inside
    (caller_region_contains_offset ⟨code.base,code.code.length⟩ (codeLoaded_iff.mp assets.code).2.1 i hi)

theorem invocation (assets : SignImages s (signAddress s.pc layout) a) (args : Buffers s) :
    Invocation false .linux (signAddress s.pc layout) a child := by
  refine ⟨h.front assets, h.loader assets, ⟨h.digest_valid, ?_⟩, ?_, h.area, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun p hp => h.readable p 1 (h.entry.stackGrant.bytes p (h.digest_inside p hp))
  · rw [h.output_eq]
    exact ⟨h.entry.outputGrant.valid, fun p hp => memoryCanWrite h.permissions (h.entry.outputGrant.writes p hp)⟩
  · intro i
    rw [h.destination]
    have inside := caller_region_contains_offset _ assets.table.valid (104 + i.val)
      (by change 104 + i.val < 464; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at inside
    have far := caller_outside_delta _ h.entry.outputGrant.valid _ (fun hit => assets.output _ ⟨hit,inside⟩)
    exact Nat.le_trans (by decide : 32 ≤ 64) far
  · rw [h.key]; exact args.key
  · rw [h.hash]
    change (s.sp - 288#64 + 160#64).toNat % 8 = 0
    have low := h.entry.stackSize
    have align := h.entry.alignment
    bv_omega
  · rw [h.destination]; exact args.destination
  · rw [h.key_eq, h.output_eq]; exact args.separate
  · rw [h.output_eq]; exact h.digest_inside.away h.entry.outputSeparate
  · rw [h.key_eq]; exact h.work_inside.away h.entry.keySeparate
  · rw [h.work_window, h.digest_window]
    exact regionSlices_disjoint _ _ _ _ _ h.entry.stackGrant.valid
      (by decide) (by change 2192 + 32 ≤ 2320; decide)

end Site

theorem CallerEntry.launch (entry : CallerEntry layout s) (images : DigestLinked layout s)
    (assets : SignImages s (signAddress s.pc layout) a) (args : Buffers s)
    (rights : ScopedPermissions (callScope layout s) s.mem) (fpcr : BitVec 32) :
    ∃ out, ∃ (c : Nested false .linux (signAddress s.pc layout)),
      BoundedTrace (program s.pc layout) s c.cpu (817 + 5 + hashInstructionBound + 4) (prefixScope layout s) ∧
      Hashed s out ∧ Launch layout s.pc out (inputs s) c ∧ Loan c (callScope layout s) ∧
      c.fpcr = fpcr ∧ c.authority = a := by
  obtain ⟨out, run, hash, call, _⟩ := entry.until_signer images
  have site := hash.site entry call
  let c : Nested false .linux (signAddress s.pc layout) :=
    ⟨invoke layout out, a, fpcr, site.invocation assets args⟩
  exact ⟨out, c, run, hash, ⟨hash.pc, hash.prepared entry, rfl⟩, site.loan rfl rights, rfl, rfl⟩

end Discv5.IDSign.ARM64
