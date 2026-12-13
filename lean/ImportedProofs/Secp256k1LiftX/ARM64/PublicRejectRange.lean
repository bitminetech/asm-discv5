import ImportedProofs.Secp256k1LiftX.ARM64.PublicCoordinate
import ImportedProofs.Secp256k1LiftX.ARM64.PublicRejectTag

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_canRead)

theorem range_exit {s : State} (h : LiftEntry s) (outside : prime ≤ originalX s) :
    ExitAccess (afterCoordinate s) ∧
      (afterCoordinate s).sp = s.sp - 288#64 ∧
      (afterCoordinate s).pc = (afterTag s).pc + 380#64 := by
  obtain ⟨table, tableValue⟩ := h.modulusResources.rangeResources h.entryGeometry
  have tag := tag_outcome s h.entryGeometry.prefix
  have coord := coordinate_decision (afterTag s) h.entryGeometry.coordinateGrant table
  have sp : (afterCoordinate s).sp = s.sp - 288#64 := coord.stack.trans tag.stack
  refine ⟨?_, sp, ?_⟩
  · have saveBase : (afterCoordinate s).sp + 192#64 = s.sp - 96#64 := by
      rw [sp]
      bv_omega
    constructor
    · rw [saveBase]
      exact h.entryGeometry.prefix.stackWrites.frameAligned
    · intro i
      rw [show (afterCoordinate s).mem = _ from coord.memory.trans tag.memory, saveBase]
      exact writeWords_canRead _ _ _ _ _ _ (h.entryGeometry.prefix.stackReads i)
  · change (runDecoded Block.coordinate.ops (afterTag s)).pc = _
    rw [coord.pc, h.entryGeometry.coordinateUnchanged, tableValue]
    simpa only [originalX] using congrArg (fun x => (afterTag s).pc + x)
      (if_neg (Nat.not_lt.mpr outside) : (if originalX s < prime then 56#64 else 380#64) = 380#64)

/-- Two callers supplying the same public out-of-range coordinate have
    identical observations through their independently scheduled first returns. -/
theorem WrapperPublic.rejected_range_schedule {s t : State} (same : WrapperPublic s t)
    (hs : LiftEntry s) (ht : LiftEntry t) (validTag : originalTag s = 2#8 ∨ originalTag s = 3#8)
    (outside : prime ≤ originalX s)
    (envS : BorrowEnvironment (wrapperScope s) (fun _ => True))
    (envT : BorrowEnvironment (wrapperScope t) (fun _ => True)) (tickS tickT : Nat) :
    ∃ events outS outT instructions,
      LinkedSchedule (images s.pc) envS tickS s events outS ∧
      LinkedSchedule (images t.pc) envT tickT t events outT ∧
      outS.pc = s.readReg64 .lr ∧ outT.pc = t.readReg64 .lr ∧ instructions = events.length := by
  let a := wrapperView s
  let b := wrapperView t
  have aEntry := hs.wrapper_view
  have bEntry := ht.wrapper_view
  have both : WrapperPublic a b :=
    ⟨same.pc, same.sp, same.resultAddress, same.pointAddress, same.link, same.tag, same.coordinate⟩
  have tagB : originalTag b = 2#8 ∨ originalTag b = 3#8 := by rw [← both.tag]; exact validTag
  have outsideB : prime ≤ originalX b := by rw [← both.coordinate]; exact outside
  have resA := invalid_range_from_entry aEntry.entryGeometry aEntry.modulusResources validTag outside
  have resB := invalid_range_from_entry bEntry.entryGeometry bEntry.modulusResources tagB outsideB
  obtain ⟨grantsA, spA, locA⟩ := range_exit aEntry outside
  obtain ⟨grantsB, spB, locB⟩ := range_exit bEntry outsideB
  have sp : (afterCoordinate a).sp = (afterCoordinate b).sp :=
    spA.trans ((congrArg (· - 288#64) both.sp).trans spB.symm)
  have pc : (afterCoordinate a).pc = (afterCoordinate b).pc := by
    rw [locA, locB, (tag_outcome a aEntry.entryGeometry.prefix).pc, (tag_outcome b bEntry.entryGeometry.prefix).pc]
    have left : a.mem.read8 (a.readReg64 .x1) = 2#8 ∨ a.mem.read8 (a.readReg64 .x1) = 3#8 := validTag
    have right : b.mem.read8 (b.readReg64 .x1) = 2#8 ∨ b.mem.read8 (b.readReg64 .x1) = 3#8 := tagB
    rw [if_pos left, if_pos right, both.pc]
  have link : (afterRangeReject a).pc = (afterRangeReject b).pc :=
    resA.returned.pc.trans (both.link.trans resB.returned.pc.symm)
  have observations := congrArg₂ (fun x y => x ++ y)
    (congrArg₂ (fun x y => x ++ y) (both.tag_events aEntry.entryGeometry.prefix bEntry.entryGeometry.prefix)
      (both.coordinate_events aEntry bEntry))
    (exit_public pc sp grantsA grantsB link)
  obtain ⟨outA, runA, retA⟩ := hs.schedule_view resA.native resA.returned.pc envS tickS
  obtain ⟨outB, runB, retB⟩ := ht.schedule_view resB.native resB.returned.pc envT tickT
  change (decodedEvents Block.tag.ops a ++ decodedEvents Block.coordinate.ops (afterTag a) ++
    decodedEvents Block.leave.ops (afterCoordinate a)) =
    (decodedEvents Block.tag.ops b ++ decodedEvents Block.coordinate.ops (afterTag b) ++
      decodedEvents Block.leave.ops (afterCoordinate b)) at observations
  rw [← observations] at runB
  exact ⟨_, outA, outB, _, runA, runB, retA, retB, rfl⟩

end Discv5.Imported.Secp256k1LiftX.ARM64
