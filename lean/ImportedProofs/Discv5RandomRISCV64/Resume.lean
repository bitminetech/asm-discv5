import ImportedProofs.Discv5RandomRISCV64.AfterCopy

namespace Discv5.Random.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform PeerWrite SamePermission
  ScheduledCopyPath projectedCPU projectedMemory projected_reg projected_permissions_rwx
  copy_virtual_state applyHistory_regs applyHistory_view applyHistory_system applyHistory_frame
  copy_system_stable frame_widen NativeEffects CopyObservationGranted nativeCopyObservation copyObservation_safe)
open Discv5.Copy.RISCV64 (Placement Entry Call Kept pointer sourcePointer link output publicTrace)

set_option maxRecDepth 16384
set_option maxHeartbeats 500000

attribute [local irreducible] copyEntered copyReturned

theorem guard_return_keeps (s : CPU) (r : Reg) (nz : r ≠ 0) (other : r ≠ 18) :
    (jumpToGuard s).reg r = s.reg r := by
  have regs : (jumpToGuard s).regs = (destinationNext s).regs := rfl
  have out : (jumpToGuard s).reg r = (destinationNext s).reg r := by
    unfold Crypto.RISCV64.CPU.reg
    rw [regs]
  rw [out]
  unfold destinationNext
  change ((s.advance 2).put 18 (s.reg 0 + s.reg 10)).reg r = _
  simp only [reg_put,if_neg nz,if_neg other,reg_advance]

theorem returned_permission (layout : TranslatedMemory) (out : RegisterMachine) (s : CPU) :
    SamePermission s (copyReturned layout out s) := by
  unfold copyReturned
  exact fun a => (projected_permissions_rwx layout out s.mem a).symm

theorem returned_registers {layout : TranslatedMemory} {linked : LinkedImage}
    {s : CPU} {m out : RegisterMachine} {events : List Discv5.Copy.RISCV64.Access}
    {p : Placement} (g : CopyRegionGrant layout p linked (copyEntered linked s) m)
    (view : VirtualState layout m (copyEntered linked s))
    (call : Call (copyAddress linked) m out events) (kept : Kept m out) :
    let after := copyReturned layout out (copyEntered linked s)
    after.pc = wrappedAddress linked + 120#64 ∧
    after.reg 10 = s.reg 18 + BitVec.ofNat 64 (portion s) ∧
    after.reg 2 = s.reg 2 ∧ after.reg 9 = s.reg 9 ∧
    remaining after = remaining s - portion s := by
  have regs := native_copy_registers view
  have shape := copy_geometry linked s
  have amount : (output m).size = portion s := by
    rw [regs.2.2.1,shape.2.2.1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    unfold portion
    omega
  have pointerOut := copy_return_pointer g.entry call
  rw [regs.1,shape.1,amount] at pointerOut
  have spFixed := protected_copy_registers view.regs kept (projectedMemory layout out (copyEntered linked s).mem)
  have fixed (r : Reg) (nz : r ≠ 0) (ra : r ≠ 1) (dst : r ≠ 10) (src : r ≠ 11)
      (len : r ≠ 12) (counter : r ≠ 19) := copy_entered_preserves linked s r nz ra dst src len counter
  dsimp only
  unfold copyReturned
  refine ⟨?_,?_,spFixed.1.trans (fixed 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
    spFixed.2.1.trans (fixed 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),?_⟩
  · change (out.regs.get? .PC).getD 0 = _
    rw [call.returns,regs.2.2.2,Option.getD_some]
    unfold copyEntered
    change ((copyPrepared linked (reduced (clamped s))).put 1 (resumePC linked .copy)).reg 1 = _
    exact (reg_put _ _ _ _).trans (by cases linked <;> rfl)
  · rw [projected_reg]
    change ((out.regs.get? .x10).map id).getD 0 = _
    rw [pointerOut]
    rfl
  · have r : (projectedCPU out (projectedMemory layout out (copyEntered linked s).mem)).reg 19#5 =
        BitVec.ofNat 64 (remaining s - portion s) := spFixed.2.2.trans shape.2.2.2.1
    have small : remaining s - portion s < 2^64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (s.reg 19#5).isLt
    change (_ : Addr).toNat = remaining s - portion s
    rw [r,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

theorem resumed_memory {layout : TranslatedMemory} {linked : LinkedImage}
    {s : CPU} {m out : RegisterMachine} {events : List Discv5.Copy.RISCV64.Access} {p : Placement}
    (g : CopyRegionGrant layout p linked (copyEntered linked s) m)
    (view : VirtualState layout m (copyEntered linked s))
    (call : Call (copyAddress linked) m out events) :
    let after := jumpToGuard (copyReturned layout out (copyEntered linked s))
    (∀ i < portion s, after.mem.read8 (s.reg 18 + BitVec.ofNat 64 i) =
      s.mem.read8 (s.reg 2 + 176#64 + BitVec.ofNat 64 i)) ∧
    (∀ a, (∀ i < portion s, a ≠ s.reg 18 + BitVec.ofNat 64 i) → after.mem.read8 a = s.mem.read8 a) := by
  have regs := native_copy_registers view
  have geom := copy_geometry linked s
  have amount : (output m).size = portion s := by
    rw [regs.2.2.1,geom.2.2.1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    unfold portion
    omega
  have dst := regs.1.trans geom.1
  have src := regs.2.1.trans geom.2.1
  have mem : (jumpToGuard (copyReturned layout out (copyEntered linked s))).mem =
      (copyReturned layout out (copyEntered linked s)).mem := by
    simp only [jumpToGuard,Instruction.step,destinationNext]
    rfl
  constructor
  · intro i inside
    have h := copy_snap_byte g call view i (amount.symm ▸ inside)
    rw [dst,src,geom.2.2.2.2] at h
    exact (congrArg (fun m : Memory => m.read8 _) mem).trans h
  · intro a outside
    have apart : ∀ i < (output m).size, a ≠ pointer m + BitVec.ofNat 64 i := by
      rw [amount,dst]
      exact outside
    have h := copy_kept_byte g call view a apart
    rw [geom.2.2.2.2] at h
    exact (congrArg (fun m : Memory => m.read8 a) mem).trans h

end Discv5.Random.RISCV64
