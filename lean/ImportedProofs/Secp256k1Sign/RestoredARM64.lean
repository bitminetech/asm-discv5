import ImportedProofs.Secp256k1Sign.InvocationARM64

namespace Discv5.IDSign.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (savedRegister frameMem)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlices_disjoint stackRegion_slice)
open Crypto.Secp256k1.Sign.ARM64 (borrowScope)
open Discv5.IDVerify.ARM64 (ExitAccess)
open Discv5.Imported.Secp256k1Sign.Supplier (Writes status)
set_option maxRecDepth 28000
set_option maxHeartbeats 4000000
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference

variable {layout : LinkLayout} {s t child : State}

theorem Site.exit_access (h : Site layout s child) : ExitAccess child := by
  have addr : child.sp + 192#64 = s.sp - 96#64 := by rw [h.sp]; bv_omega
  have valid : (saved s).Valid :=
    stackRegion_valid s.sp 96 (Nat.le_trans (by decide) h.entry.stackSize)
  refine ⟨by rw [addr]; exact h.entry.saveAccess.frameAligned, ?_⟩
  intro i
  rw [addr]
  apply h.readable
  exact caller_region_read _ _ valid (fun p hp => h.entry.stackGrant.bytes p (saved_inside h.entry p hp))
    (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 96; omega)

theorem Site.visible (h : Site layout s child) (i : Nat) (hi : i < 96) :
    let p := s.sp - 96 + BitVec.ofNat 64 i
    (callScope layout s).protected p ∧
      ¬ (borrowScope false .linux (signAddress s.pc layout) child).exclusive p := by
  have valid : (saved s).Valid :=
    stackRegion_valid s.sp 96 (Nat.le_trans (by decide) h.entry.stackSize)
  have seen := caller_region_contains_offset _ valid i hi
  have full := saved_inside h.entry _ seen
  refine ⟨.inr (.inl full), ?_⟩
  rintro (inside | overlap)
  · rw [h.private_window] at inside
    have part : saved s = regionSlice (stack s) 2224 96 :=
      (stackRegion_slice s.sp 2320 2224 96 (by decide)).symm
    have fragment : (regionSlice (stack s) 2224 96).Contains ((saved s).base + BitVec.ofNat 64 i) := by
      rw [← part]; exact seen
    exact regionSlices_disjoint _ 0 2032 2224 96 h.entry.stackGrant.valid
      (by decide) (by change 2224 + 96 ≤ 2320; decide) _ ⟨inside,fragment⟩
  · rw [h.output_eq] at overlap
    exact h.entry.outputSeparate _ ⟨full,overlap⟩

variable {c : Nested false .linux (signAddress s.pc layout)}

theorem Launch.saved_frame (call : Launch layout s.pc t (inputs s) c)
    (entry : CallerEntry layout s) (hash : Hashed s t) :
    Frame s c.cpu := by
  have site := hash.site entry call.dispatches
  apply frame_of_entry site.sp site.exit_access
  intro i hi
  rw [call.dispatches.memory]
  exact hash.savedCells _ (caller_region_contains_offset (saved s)
    (stackRegion_valid s.sp 96 (Nat.le_trans (by decide) entry.stackSize)) i hi)

structure Returned (s final : State) (rc : BitVec 64) : Prop where
  pc : final.pc = s.readReg64 .lr
  stack : final.sp = s.sp
  saved : ∀ i : Fin 12, final.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  result : final.readReg64 .x0 = BitVec.ofNat 64 (status (reference (inputs s)))
  output : Writes s.mem final.mem (s.readReg64 .x4) rc (reference (inputs s))
  live : final.status = .Running

theorem Scheduled.returned {env : BorrowEnvironment (callScope layout s) (fun _ => True)}
    {tick actual events out} (run : Scheduled c env tick actual events out)
    (call : Launch layout s.pc t (inputs s) c)
    (entry : CallerEntry layout s) (hash : Hashed s t) :
    Returned s (doneState (translate out)) (out.readReg64 .x0) := by
  have site := hash.site entry call.dispatches
  have frame := run.frame (call.saved_frame entry hash) site.visible
  obtain ⟨pc, stack, regs, result, writes, live⟩ := (call.resumed run.2.1).returned frame
  rw [hash.output] at writes
  refine ⟨pc, stack, regs, result, ⟨writes.code, ?_, writes.success⟩, live.trans run.2.1.live⟩
  intro failed i
  apply (writes.failure failed i).trans
  apply site.outside
  intro hit
  exact entry.outputSeparate _ ⟨hit,caller_region_contains_offset _ entry.outputGrant.valid i.val i.isLt⟩

end Discv5.IDSign.ARM64
