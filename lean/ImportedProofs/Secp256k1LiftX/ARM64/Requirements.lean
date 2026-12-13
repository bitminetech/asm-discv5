import ImportedProofs.Secp256k1LiftX.ARM64.PublicReturn
import ImportedProofs.Secp256k1LiftX.ARM64.SuccessPath
import Proofs.ARM64.ImportedABI

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.Baseline (CallAccess)

/-- Expected type for the local ARM64 import. The routine uses the caller's
    writable 96-byte internal point buffer and a 448-byte exclusive stack loan.
    The caller must hold the input and image stable. Status and the successful
    Montgomery coordinates are determined by the public compressed point bytes.
    For an in-range nonsquare, the internal buffer can retain the public X value. -/
def firstReturnRequirements : Prop :=
  ∀ {s : State}, LiftEntry s →
    (∀ routine, (images s.pc routine).fetch (s.readReg64 .lr) = none) →
    ∀ (environment : BorrowEnvironment (wrapperScope s) (fun _ => True)) (tick : Nat),
    ∃ events out, LinkedSchedule (images s.pc) environment tick s events out ∧
      events.length ≤ 120000 ∧
      (∀ e ∈ events, CallAccess (wrapperScope s) (observedAccessEvent e)) ∧
      (∀ e ∈ events, e.pc ≠ s.readReg64 .lr) ∧
      out.pc = s.readReg64 .lr ∧ out.status = .Running ∧ ModeledCPUABI s out ∧
      (∀ addr, (wrapperScope s).protected addr → ¬(wrapperScope s).exclusive addr →
        out.mem.cells addr = s.mem.cells addr) ∧
      (∀ otherEvents otherOut, LinkedSchedule (images s.pc) environment tick s otherEvents otherOut →
        otherEvents <+: events ∧
        (otherOut.pc = s.readReg64 .lr → otherEvents = events ∧ otherOut = out)) ∧
      match liftX (originalTag s).toNat (originalX s) with
      | none => out.readReg64 .x0 = 5#64 ∧ rejectionMemory s out
      | some point => out.readReg64 .x0 = 0#64 ∧ returnedPoint s out = montgomeryPoint point

/-- Points, addresses, and encoding are public. Scheduled observations and cost agree across admitted callers. -/
def publicReturnRequirements : Prop :=
  ∀ {s t : Arm64.State}, WrapperPublic s t → LiftEntry s → LiftEntry t →
    (∀ r, (images s.pc r).fetch (s.readReg64 .lr) = none) →
    (∀ r, (images t.pc r).fetch (t.readReg64 .lr) = none) →
    ∀ (envS : BorrowEnvironment (wrapperScope s) (fun _ => True))
      (envT : BorrowEnvironment (wrapperScope t) (fun _ => True)) (tickS tickT : Nat),
    ∃ events outS outT steps,
      Crypto.ARM64.Linked.LinkedSchedule (images s.pc) envS tickS s events outS ∧
      Crypto.ARM64.Linked.LinkedSchedule (images t.pc) envT tickT t events outT ∧
      outS.pc = s.readReg64 .lr ∧ outT.pc = t.readReg64 .lr ∧
      steps = events.length ∧ steps ≤ 120000 ∧
      (∀ observed out, Crypto.ARM64.Linked.LinkedSchedule (images s.pc) envS tickS s observed out →
        observed <+: events ∧ (out.pc = s.readReg64 .lr → observed = events)) ∧
      (∀ observed out, Crypto.ARM64.Linked.LinkedSchedule (images t.pc) envT tickT t observed out →
        observed <+: events ∧ (out.pc = t.readReg64 .lr → observed = events))

/-- Inclusive aligned stack endpoints under all admissible schedules. -/
def stackRequirements : Prop :=
  ∀ {s : State}, LiftEntry s →
    (∀ routine, (images s.pc routine).fetch (s.readReg64 .lr) = none) →
    ∀ (environment : BorrowEnvironment (wrapperScope s) (fun _ => True)) (tick : Nat)
      {events out}, LinkedSchedule (images s.pc) environment tick s events out →
      ∀ e ∈ events, ∀ sp ∈ [e.sp, e.nextSP],
        s.sp.toNat - 448 ≤ sp.toNat ∧ sp.toNat ≤ s.sp.toNat ∧ sp.toNat % 16 = 0

end Discv5.Imported.Secp256k1LiftX.ARM64
