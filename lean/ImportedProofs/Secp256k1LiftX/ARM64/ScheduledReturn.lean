import ImportedProofs.Secp256k1LiftX.ARM64.WrapperView

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.Baseline (Region CallAccess)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Discv5.MessageDecrypt.ARM64 (ChildBorrow viewMemory_refines viewMemory_scoped)

private theorem corresponding_limb {s serial out : State} (entry : LiftEntry s)
    (same : SameOctetsOn (wrapperScope s).protected serial.mem out.mem) (offset : Nat)
    (size : offset + 32 ≤ 96) :
    readLimbs serial.mem ((outputRegion s).base + BitVec.ofNat 64 offset) =
      readLimbs out.mem ((outputRegion s).base + BitVec.ofNat 64 offset) := by
  have word (i : Nat) (fits : i + 8 ≤ 32) :
      serial.mem.read64 (((outputRegion s).base + BitVec.ofNat 64 offset) + BitVec.ofNat 64 i) =
        out.mem.read64 (((outputRegion s).base + BitVec.ofNat 64 offset) + BitVec.ofNat 64 i) := by
    apply readSized_octets_eq serial.mem out.mem _ .X64 false
    intro k hk
    have within : offset + i + k < (outputRegion s).bytes := by
      change k < 8 at hk
      change offset + i + k < 96
      omega
    apply same _ (Or.inr (Or.inr ?_))
    simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using
      caller_region_contains_offset (outputRegion s) entry.points.toReadable.valid (offset + i + k) within
  have lo := word 0 (by decide)
  rw [BitVec.add_zero] at lo
  unfold readLimbs
  rw [lo, word 8 (by decide), word 16 (by decide), word 24 (by decide)]

private theorem corresponding_point {s serial out : State} (entry : LiftEntry s)
    (same : SameOctetsOn (wrapperScope s).protected serial.mem out.mem) :
    returnedPoint s serial = returnedPoint s out := by
  unfold returnedPoint LimbSlot.contents
  have x := corresponding_limb entry same 0 (by decide)
  have y := corresponding_limb entry same 32 (by decide)
  have z := corresponding_limb entry same 64 (by decide)
  change ProjectivePoint.mk (readLimbs serial.mem ((outputRegion s).base + 0#64)).value
      (readLimbs serial.mem ((outputRegion s).base + 32#64)).value
      (readLimbs serial.mem ((outputRegion s).base + 64#64)).value =
    ProjectivePoint.mk (readLimbs out.mem ((outputRegion s).base + 0#64)).value
      (readLimbs out.mem ((outputRegion s).base + 32#64)).value
      (readLimbs out.mem ((outputRegion s).base + 64#64)).value
  rw [x, y, z]

/-- Replay with original native permissions and arbitrary peers respecting the
    public image/input and the private output/448-byte stack loan. -/
theorem scheduled_first_return {s : State} (entry : LiftEntry s)
    (continuation : ∀ routine, (images s.pc routine).fetch (s.readReg64 .lr) = none)
    (environment : BorrowEnvironment (wrapperScope s) (fun _ => True)) (tick : Nat) :
    ∃ events out, LinkedSchedule (images s.pc) environment tick s events out ∧
      events.length ≤ 120000 ∧
      (∀ e ∈ events, CallAccess (wrapperScope s) (observedAccessEvent e)) ∧
      (∀ e ∈ events, e.pc ≠ s.readReg64 .lr) ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = .Running ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      (∀ addr, (wrapperScope s).protected addr → ¬(wrapperScope s).exclusive addr →
        out.mem.cells addr = s.mem.cells addr) ∧
      match liftX (originalTag s).toNat (originalX s) with
      | none => out.readReg64 .x0 = 5#64 ∧ rejectionMemory s out
      | some point => out.readReg64 .x0 = 0#64 ∧ returnedPoint s out = montgomeryPoint point := by
  let view := wrapperView s
  have loans : ChildBorrow (wrapperScope s) (wrapperScope s) := ⟨fun _ h => h, fun _ h => h⟩
  have permissions : ScopedPermissions (wrapperScope s) view.mem := viewMemory_scoped _ _
  have memory := viewMemory_refines (wrapperScope s) s.mem entry.wrapper_materialized
  obtain ⟨events, serial, path, cost, first, pc, sp, live, saved, _, result⟩ :=
    serial_first_return entry.wrapper_view continuation
  obtain ⟨out, schedule, cpu, refines, unchanged⟩ :=
    Discv5.MessageDecrypt.ARM64.LinkedExecution.schedule_refined path loans environment permissions tick s
      (wrapper_view_projection s) memory
  have reg (r : Arm64.Reg) : serial.readReg64 r = out.readReg64 r := by
    simpa only [projection_read64] using congrArg (fun c : State => c.readReg64 r) cpu
  have toPC : serial.pc = out.pc := by simpa only [projection_pc] using congrArg State.pc cpu
  have toSP : serial.sp = out.sp := by simpa only [projection_sp] using congrArg State.sp cpu
  have toLive : serial.status = out.status := by simpa only [projection_status] using congrArg State.status cpu
  refine ⟨events, out, schedule, cost, path.borrowed_accesses permissions, first, toPC.symm.trans pc,
    toSP.symm.trans sp, toLive.symm.trans live, fun i => (reg _).symm.trans (saved i), unchanged, ?_⟩
  change (match liftX (originalTag s).toNat (originalX s) with
    | none => serial.readReg64 .x0 = 5#64 ∧ rejectionMemory s serial
    | some point => serial.readReg64 .x0 = 0#64 ∧ returnedPoint s serial = montgomeryPoint point) at result
  cases outcome : liftX (originalTag s).toNat (originalX s) with
  | none =>
    simp only [outcome] at result
    refine ⟨(reg .x0).symm.trans result.1, ?_, ?_⟩
    · intro good
      have x := corresponding_limb entry refines.octets 0 (by decide)
      change LimbSlot.pointX.contents s serial = LimbSlot.pointX.contents s out at x
      rw [← x]
      exact result.2.1 good
    · intro p inside unchangedOutput
      have octet := refines.octets p (.inr (.inr inside))
      exact octet.symm.trans (result.2.2 p inside unchangedOutput)
  | some point =>
    simp only [outcome] at result
    exact ⟨(reg .x0).symm.trans result.1, (corresponding_point entry refines.octets).symm.trans result.2⟩

end Discv5.Imported.Secp256k1LiftX.ARM64
