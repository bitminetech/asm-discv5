import Proofs.Discv5IDVerifyARM64SupplierPair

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

theorem stack_window (regs : VerifyRegisters s t layout) :
    privateStack t = regionSlice (stack s) 0 1856 := by
  unfold privateStack stack stackRegion regionSlice
  rw [regs.sp,BitVec.sub_sub,BitVec.add_zero]
  rfl

structure Access (t : State) : Prop where
  workspace : Writable t.mem (privateStack t)
  key : Readable t.mem (keyBuffer t)
  hash : Readable t.mem (messageBuffer t)
  sig : Readable t.mem (signatureBuffer t)
  result : Writable t.mem (resultBuffer t)

theorem Access.projected (a : Access t) (base : Addr) : Access (project base t) := by
  exact ⟨viewMemory_writable a.workspace (scope := borrowScope base t)
      (fun _ h => .inl h),
    viewMemory_readable a.key (scope := borrowScope base t)
      (fun _ h => .inl (.inr (.inr (.inl h)))),
    viewMemory_readable a.hash (scope := borrowScope base t)
      (fun _ h => .inl (.inr (.inr (.inr (.inl h))))),
    viewMemory_readable a.sig (scope := borrowScope base t)
      (fun _ h => .inl (.inr (.inr (.inr (.inr h))))),
    viewMemory_writable a.result (scope := borrowScope base t) (fun _ h => .inr h)⟩

theorem child_access (entry : CallerEntry layout s) (h : Hashed s u)
    (regs : VerifyRegisters s t layout) (mem : t.mem = u.mem) : Access t := by
  have read {r} (g : Readable s.mem r) : Readable t.mem r := by
    rw [mem]
    exact ⟨g.valid,fun p hp => h.readable _ _ (g.bytes p hp)⟩
  have write {r} (g : Writable s.mem r) : Writable t.mem r := by
    refine ⟨read g.toReadable,?_⟩
    rw [mem]
    exact fun p hp => memoryCanWrite h.permissions (g.writes p hp)
  have v := entry.stackGrant.toReadable.valid
  have sig := entry.headerGrant.valid
  have bound : 0 + 1856 ≤ (stack s).bytes := by change 0 + 1856 ≤ 2144; decide
  have within := regionSlice_inside _ _ _ v bound
  constructor
  · rw [stack_window regs]
    exact write ⟨⟨regionSlice_valid _ _ _ v bound,
      fun p hp => entry.stackGrant.bytes p (within p hp)⟩,
      fun p hp => entry.stackGrant.writes p (within p hp)⟩
  · rw [keyBuffer,regs.key]
    exact read entry.keyGrant
  · rw [messageBuffer,regs.digest]
    change Readable _ (digestBuffer s)
    rw [digestWindow]
    have fits : 2016 + 32 ≤ (stack s).bytes := by change 2016 + 32 ≤ 2144; decide
    exact read ⟨regionSlice_valid _ _ _ v fits,
      fun p hp => entry.stackGrant.bytes p (regionSlice_inside _ _ _ v fits p hp)⟩
  · rw [signatureBuffer,regs.signature]
    have fits : 96 + 64 ≤ (callerHeader s).bytes := by change 96 + 64 ≤ 1064; decide
    exact read ⟨regionSlice_valid _ _ _ sig fits,
      fun p hp => entry.headerGrant.bytes p (regionSlice_inside _ _ _ sig fits p hp)⟩
  · rw [resultBuffer,regs.output]
    exact write entry.outputGrant

theorem prepared_access (entry : CallerEntry layout s) (h : Hashed s u) (base : Addr) :
    Access (project base (verifyChild layout s u)) := by
  obtain ⟨_,regs,mem,_⟩ := prepareVerify entry h
  exact (child_access entry h regs mem).projected _

end Discv5.IDVerify.Supplier.ARM64
