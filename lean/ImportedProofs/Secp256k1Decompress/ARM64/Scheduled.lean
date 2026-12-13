import ImportedProofs.Secp256k1Decompress.ARM64.View
import ImportedProofs.Secp256k1Decompress.ARM64.Serial

import ImportedProofs.Secp256k1Decompress.ARM64.RejectAccess
import ImportedProofs.Secp256k1Decompress.ARM64.Platform

namespace Discv5.Imported.Secp256k1Decompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModPow.ARM64 (SystemFrame)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.Ed25519.PublicKey.ARM64 (PermissionRefines)
open Discv5.MessageDecrypt.ARM64 (ChildBorrow)
open Secp256k1LiftX (liftX)

private theorem borrow_self (b : BorrowScope) : ChildBorrow b b :=
  ⟨fun _ held => held, fun _ held => held⟩

private theorem projectedReg {a b : State} (same : CPUProjection a = CPUProjection b)
    (r : Arm64.Reg) : a.readReg64 r = b.readReg64 r := by
  simpa only [projection_read64] using congrArg (fun s : State => s.readReg64 r) same

private theorem coordinate_transport {s : State} (h : Entry s) {a b : Arm64.Memory}
    (same : PermissionRefines (scope s).protected a b)
    (off : Nat) (bound : off + 32 ≤ 64) :
    coordinateAt a ((output s).base + BitVec.ofNat 64 off) =
      coordinateAt b ((output s).base + BitVec.ofNat 64 off) := by
  unfold coordinateAt
  apply List.ext_getElem
  · simp
  · intro i hi _
    have fits : i < 32 := by simpa only [List.length_ofFn] using hi
    simp only [List.getElem_ofFn, BitVec.add_assoc, ← BitVec.ofNat_add]
    have inside := caller_region_contains_offset _ h.outputGrant.toReadable.valid (off + i)
      (by change off + i < 64; omega)
    rw [same.octets _ (.inr (.inr inside))]

private theorem output_transport {s : State} (h : Entry s) {a b : State}
    (same : PermissionRefines (scope s).protected a.mem b.mem) :
    outputAt s a = outputAt s b := by
  unfold outputAt
  rw [coordinate_transport h same 32 (by decide)]
  have low := coordinate_transport h same 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at low
  rw [low]

structure ScheduledResult (s out : State) : Prop where
  running : out.status = .Running
  stackRestored : out.sp = s.sp
  continuation : out.pc = s.readReg64 .lr
  preserved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  platform : SystemFrame s out
  returnedStatus : out.readReg64 .x0 = BitVec.ofNat 64 (status (reference (inputTag s) (inputX s)))
  sharedFrame : ∀ p, (scope s).protected p → ¬ (scope s).exclusive p → out.mem.cells p = s.mem.cells p
  result : match reference (inputTag s) (inputX s) with
    | some bytes => outputAt s out = bytes
    | none => ∀ p, (output s).Contains p → out.mem.cells p = s.mem.cells p

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem Entry.schedule_serial {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : LinkedExecution (images s.pc) (view s) events t) (result : SerialResult (view s) t)
    (traced : hasSerialTrace (view s) t events)
    (env : BorrowEnvironment (scope s) (fun _ => True)) (tick : Nat) :
    ∃ out, LinkedSchedule (images s.pc) env tick s events out ∧ ScheduledResult s out := by
  have platform := serial_platform run
  obtain ⟨out, scheduled, cpu, permissions, frame⟩ :=
    Discv5.MessageDecrypt.ARM64.LinkedExecution.schedule_refined run (borrow_self _) env
      (view_permissions s) tick s (view_projection s) h.view_refines
  have source : SystemFrame s (view s) := by
    exact (RegisterFrame.refl _ s).of_projection (view_projection s).symm
  have platform : SystemFrame s out := (source.trans platform).of_projection cpu
  have resultRef : reference (inputTag (view s)) (inputX (view s)) =
      reference (inputTag s) (inputX s) := rfl
  have kept (i : Fin 12) : out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val) :=
    ((projectedReg cpu _).symm.trans (result.preserved i)).trans (projectedReg (view_projection s) _)
  have sp := congrArg State.sp cpu
  simp only [projection_sp] at sp
  refine ⟨out, scheduled, ⟨(congrArg State.status cpu).symm.trans result.running,
    sp.symm.trans result.stackRestored, (congrArg State.pc cpu).symm.trans result.continuation,
    kept, platform, (projectedReg cpu _).symm.trans result.returnedStatus, frame, ?_⟩⟩
  have value := result.result
  rw [resultRef] at value
  cases ref : reference (inputTag s) (inputX s) with
  | none =>
    intro p hp
    have held : (scope s).protected p := .inr (.inr hp)
    have invalid : liftX (inputTag (view s)) (inputX (view s)) = none := by
      cases result : liftX (inputTag (view s)) (inputX (view s)) with
      | none => rfl
      | some point =>
        have impossible : reference (inputTag (view s)) (inputX (view s)) ≠ none := by
          simp only [reference, result, Option.map_some, ne_eq, reduceCtorEq, not_false_eq_true]
        exact False.elim (impossible (resultRef.trans ref))
    have rejected : hasRejectedTrace (view s) t events := by
      simpa only [hasSerialTrace, invalid] using traced
    exact scheduled_preserves_cells scheduled p held (fun event member written =>
      h.stackOutput p ⟨h.admit_view.rejectWritesStack rejected event member p written, hp⟩)
  | some bytes =>
    rw [ref] at value
    exact (output_transport h permissions).symm.trans value

theorem Entry.peer_independent_first_return {s : State} (h : Entry s)
    (inverseExponent : (readLimbs s.mem (s.pc + 0x1b48#64)).value =
      Secp256k1PointAffine.inverseExponent)
    (outside : ∀ r, (images s.pc r).fetch (s.readReg64 .lr) = none) :
    ∃ events : List InstructionObservation,
      events.length ≤ 236715 ∧
      (∀ event ∈ events, event.pc ≠ s.readReg64 .lr) ∧
      (∀ event ∈ events, CallAccess (scope s) (observedAccessEvent event)) ∧
      ∀ (env : BorrowEnvironment (scope s) (fun _ => True)) (tick : Nat),
        ∃ out, LinkedSchedule (images s.pc) env tick s events out ∧ ScheduledResult s out := by
  obtain ⟨events, t, run, bound, result, traced, first⟩ := h.admit_view.serial_first_return inverseExponent outside
  exact ⟨events, bound, first, run.borrowed_accesses (view_permissions s), h.schedule_serial run result traced⟩

theorem Entry.scheduled_first_return {s : State} (h : Entry s)
    (inverseExponent : (readLimbs s.mem (s.pc + 0x1b48#64)).value =
      Secp256k1PointAffine.inverseExponent)
    (outside : ∀ r, (images s.pc r).fetch (s.readReg64 .lr) = none)
    (env : BorrowEnvironment (scope s) (fun _ => True)) (tick : Nat) :
    ∃ events out, LinkedSchedule (images s.pc) env tick s events out ∧
      events.length ≤ 236715 ∧ ScheduledResult s out ∧
      (∀ event ∈ events, event.pc ≠ s.readReg64 .lr) ∧
      (∀ event ∈ events, CallAccess (scope s) (observedAccessEvent event)) := by
  obtain ⟨events, bound, first, access, complete⟩ := h.peer_independent_first_return inverseExponent outside
  obtain ⟨out, run, result⟩ := complete env tick
  exact ⟨events, out, run, bound, result, first, access⟩

end Discv5.Imported.Secp256k1Decompress.ARM64
