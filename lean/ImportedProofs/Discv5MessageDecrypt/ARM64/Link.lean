import ImportedProofs.Discv5MessageDecrypt.ARM64.Code
import Equal.Discv5CopyARM64
import Proofs.AES128GCMAD.ARMEqual

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.AES128CTR.ARM64 (RegisterFrame platformReserved)

set_option maxHeartbeats 4500000


inductive Routine where
  | wrapper
  | copy
  | gcm (child : Crypto.AES128GCMAD.ARM64.Image)

def imageAt (base copy gcm : BitVec 64) (calls : CallWords) : Routine → Program
  | .wrapper => program base calls
  | .copy => Discv5.Copy.ARM64.program copy
  | .gcm child => Crypto.AES128GCMAD.ARM64.imageAt gcm child

structure ChildBorrow (parent child : BorrowScope) : Prop where
  protects : ∀ p, child.protected p → parent.protected p
  exclusive : ∀ p, child.exclusive p → parent.exclusive p

def ChildBorrow.environment {parent child : BorrowScope} (loans : ChildBorrow parent child)
    (env : BorrowEnvironment parent (fun _ => True)) (tick : Nat) :
    BorrowEnvironment child (fun _ => True) where
  advance i := env.advance (tick + i)
  event i := env.event (tick + i)
  cpu i s := env.cpu (tick + i) s
  cells i s _ p inside := env.cells (tick + i) s trivial p (loans.protects p inside)
  accesses i s _ :=
    let grants := env.accesses (tick + i) s trivial
    ⟨fun p h => grants.1 p (loans.exclusive p h),
      fun p h => grants.2.1 p (loans.protects p h),
      fun p h => grants.2.2.1 p (loans.protects p h),
      fun p h => grants.2.2.2 p (loans.protects p h)⟩

theorem ChildBorrow.access {parent child : BorrowScope} (loans : ChildBorrow parent child)
    {event : AccessEvent} (granted : CallAccess child event) : CallAccess parent event :=
  ⟨fun p h => loans.protects p (granted.1 p h),
    fun p h => loans.exclusive p (granted.2.1 p h), granted.2.2⟩

theorem lift_gcm_schedule {base copy gcm : BitVec 64} {calls : CallWords}
    {parent child : BorrowScope} (loans : ChildBorrow parent child)
    (env : BorrowEnvironment parent (fun _ => True)) {start : Nat}
    {s t : State} {events : List InstructionObservation} {tick : Nat}
    (ran : LinkedSchedule (Crypto.AES128GCMAD.ARM64.imageAt gcm) (loans.environment env start) tick s events t) :
    LinkedSchedule (imageAt base copy gcm calls) env (start + tick) s events t := by
  induction ran with
  | nil tick s => exact .nil (start + tick) s
  | @step tick s out op routine rest allowed running decoded fetched global safe _ ih =>
    have nextTick : start + (tick + 1) = start + tick + 1 := (Nat.add_assoc _ _ _).symm
    rw [nextTick] at ih
    exact @LinkedSchedule.step Routine (imageAt base copy gcm calls) parent env
      (start + tick) s out op (.gcm routine) rest allowed running decoded fetched global safe ih

/-- The actual linked GCM instructions establish the subcall result and observations.
This lemma runs them in a subloan at the current parent schedule tick. -/
theorem gcm_call {base copy gcm : BitVec 64} {calls : CallWords}
    {parent : BorrowScope} (call : Crypto.AES128GCMAD.ARM64.Invocation gcm)
    (borrows : ChildBorrow parent call.scope) (env : BorrowEnvironment parent (fun _ => True)) (tick : Nat) :
    ∃ out events, LinkedSchedule (imageAt base copy gcm calls) env tick call.cpu events out ∧
      events.length ≤ Crypto.AES128GCMAD.ARM64.budget call ∧
      (Crypto.AES128GCMAD.ARM64.Result call out ∧ RegisterFrame platformReserved call.cpu out) ∧
      ∀ event ∈ events, CallAccess parent (observedAccessEvent event) := by
  have verified : Crypto.AES128GCMAD.ARM64.specification.Complete := Crypto.AES128GCMAD.ARM64.aes128_gcm_ad.equal.referenceAndSafety
  obtain ⟨out, events, ran, bound, result, grants⟩ := verified call (borrows.environment env tick)
  have run := lift_gcm_schedule (base := base) (copy := copy) (calls := calls) borrows env
    (start := tick) (tick := 0) ran
  exact ⟨out, events, by simpa only [Nat.add_zero] using run, bound, result,
    fun e hit => borrows.access (grants e hit _ (List.mem_singleton.mpr rfl))⟩

end Discv5.MessageDecrypt.ARM64
