import Proofs.Discv5ShellReceiveMacOSTimerService

namespace Discv5.ShellReceive.MacOS
open Discv5.ShellReceive (validError)
open MacOSAbsoluteClock (modulus)

/-- kevent64 receives one EV_RECEIPT change and a writable slot for one
event. The receipt is emitted even when the timer is already active.
A nonnegative return copies exactly one receipt. The immediate kevent64
entry has no pthread cancellation check on the audited XNU runtime. -/
inductive Registration (origin due : Nat) where
  | systemError (errno : UInt32) (valid : validError .macos errno)
  | receiptError (errno : UInt32) (valid : validError .macos errno)
  | queued (generation : Nat) (nonzero : due ≠ 0)
  | active (generation checkTick : Nat) (ordered : origin ≤ checkTick)
      (activated : due ≤ checkTick % modulus)

structure Kevent64Receipt where
  ident : BitVec 64
  filter : BitVec 16
  flags : BitVec 16
  fflags : BitVec 32
  data : BitVec 64
  userData : BitVec 64
  ext0 : BitVec 64
  ext1 : BitVec 64

def registrationReceipt (data : BitVec 64) : Kevent64Receipt :=
  ⟨1, -7, 0x4051, 0x188, data, 0, 0, 0⟩

def Registration.copyout : Registration origin due → Option Kevent64Receipt
  | .systemError .. => none
  | .receiptError errno _ => some (registrationReceipt (errno.toBitVec.zeroExtend 64))
  | .queued .. | .active .. => some (registrationReceipt 0)

def Registration.result : Registration origin due → Option (BitVec 32)
  | .systemError .. => some (-1)
  | .receiptError .. | .queued .. | .active .. => some 1

def Registration.timer : Registration origin due → TimerState
  | .systemError .. | .receiptError .. => .vacant
  | .queued gen _ => .enqueued due gen
  | .active gen tick _ _ => .active due gen tick

theorem Registration.active_or_enqueued {registration : Registration origin due}
    (receipt : registration.copyout = some (registrationReceipt 0)) :
    registration.timer.Due due ∧ registration.timer.ActivationValid origin := by
  cases registration with
  | queued gen _ => exact ⟨.queued gen, trivial⟩
  | active gen tick order due => exact ⟨.active gen tick, order, due⟩
  | systemError => cases receipt
  | receiptError errno valid =>
    have value := congrArg (fun r : Option Kevent64Receipt => (r.map Kevent64Receipt.data)) receipt
    change some (errno.toBitVec.zeroExtend 64) = some 0#64 at value
    have zero := congrArg BitVec.toNat (Option.some.inj value)
    have width : errno.toNat < 2^64 := Nat.lt_trans errno.toBitVec.isLt (by decide)
    change (errno.toBitVec.setWidth 64).toNat = 0 at zero
    rw [BitVec.toNat_setWidth] at zero
    change errno.toNat % 2^64 = 0 at zero
    rw [Nat.mod_eq_of_lt width] at zero
    exact False.elim (Nat.ne_of_gt valid.1 zero)

theorem Registration.only_valid_return_count (registration : Registration origin due)
    (normal : registration.result = some value) (notError : value ≠ -1) :
    value = 1 ∧ ∃ receipt, registration.copyout = some receipt := by
  cases registration <;> cases normal
  · cases (notError rfl)
  all_goals exact ⟨rfl, _, rfl⟩

end Discv5.ShellReceive.MacOS
