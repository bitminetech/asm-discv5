import Proofs.Discv5ShellReceiveMacOSWait

namespace Discv5.ShellReceive.MacOS
open MacOSWait
open MacOSAbsoluteClock
open Discv5.ShellReceive (Event ReceiveRequest ReceiveReply validError received)

def nativeIdle (errno : UInt32) : Event := .idle (UInt64.ofNat errno.toNat)

/-- Native failures and UDP transfers retain their existing status mapping.
Expiry is backed by the clock decision or by a due receipt from the sole
timer on the privately owned queue. -/
inductive Completion (request : ReceiveRequest) (wait : WaitPlan) (origin : Nat) : Event → Prop
  | allocationError (due : Nat) (armed : wait = .timer due) (errno : UInt32)
      (positive : validError .macos errno) : Completion request wait origin (nativeIdle errno)
  | registrationError (due : Nat) (armed : wait = .timer due) (errno : UInt32)
      (positive : validError .macos errno) : Completion request wait origin (nativeIdle errno)
  | pollError (errno : UInt32) (positive : validError .macos errno) :
      Completion request wait origin (nativeIdle errno)
  | selectAllocationError (due : Nat) (armed : wait = .timer due) (errno : UInt32)
      (positive : validError .macos errno) : Completion request wait origin (nativeIdle errno)
  | selectError (due : Nat) (armed : wait = .timer due) (errno : UInt32)
      (positive : validError .macos errno) : Completion request wait origin (nativeIdle errno)
  | immediateElapsed (immediate : wait = .immediate) : Completion request wait origin (.idle 0)
  | timerElapsed (due serviceTick : Nat) (armed : wait = .timer due)
      (ordered : origin ≤ serviceTick) (activated : due ≤ serviceTick % modulus) :
      Completion request wait origin (.idle 0)
  | socket (revents : UInt16) (ready : revents ≠ 0) (reply : ReceiveReply)
      (valid : reply.Valid .macos request) :
      Completion request wait origin (received .macos request reply)

  | selectedSocket (due : Nat) (armed : wait = .timer due) (reply : ReceiveReply)
      (valid : reply.Valid .macos request) :
      Completion request wait origin (received .macos request reply)

def Expiry (scale : Scale) (deadline before origin : Nat) : Prop :=
  deadline ≤ scale.sample before ∨ deadline ≤ scale.sample origin ∨
    (before * scale.numerator / modulus) * modulus + threshold deadline scale.denominator <
      origin * scale.numerator ∨
    ∃ due serviceTick,
      plan scale deadline (scale.sample before) origin = .timer due ∧
        (origin / modulus) * modulus + due ≤ serviceTick ∧
        ((origin % modulus) * scale.numerator / modulus) * modulus +
          threshold deadline scale.denominator ≤ due * scale.numerator

theorem native_idle_nonzero (errno : UInt32) (positive : validError .macos errno) :
    nativeIdle errno ≠ .idle 0 := by
  intro same
  have value := Event.idle.inj same
  have nat := congrArg UInt64.toNat value
  have bound : errno.toNat < 2^64 := by have := errno.toBitVec.isLt; exact Nat.lt_trans this (by decide)
  change errno.toNat % 2^64 = 0 at nat
  rw [Nat.mod_eq_of_lt bound] at nat
  exact (Nat.ne_of_gt positive.1) nat

theorem receive_ne_expiry {request : ReceiveRequest} {reply : ReceiveReply}
    (valid : reply.Valid .macos request) : received .macos request reply ≠ .idle 0 := by
  cases reply with
  | failed errno writes => exact native_idle_nonzero errno valid.1
  | oversized datagram => exact False.elim (by cases valid.1)
  | transferred datagram =>
    cases h : Discv5.ShellEndpoint.reference datagram.sender with
    | mk status sender =>
      by_cases unsupported : status = 0#64
      · simp only [received, h, unsupported]
        intro impossible
        exact (by decide : (47 : UInt64) ≠ 0) (Event.idle.inj impossible)
      · simp [received, h, unsupported]

theorem zero_idle_has_clock_evidence {scale : Scale} {deadline before origin : Nat}
    {request : ReceiveRequest} (order : before ≤ origin)
    (finished : Completion request (plan scale deadline (scale.sample before) origin) origin (.idle 0)) :
    Expiry scale deadline before origin := by
  generalize same : (.idle 0 : Event) = event at finished
  cases finished with
  | allocationError due armed errno positive => exact False.elim (native_idle_nonzero errno positive same.symm)
  | registrationError due armed errno positive => exact False.elim (native_idle_nonzero errno positive same.symm)
  | pollError errno positive => exact False.elim (native_idle_nonzero errno positive same.symm)
  | selectAllocationError due armed errno positive =>
    exact False.elim (native_idle_nonzero errno positive same.symm)
  | selectError due armed errno positive =>
    exact False.elim (native_idle_nonzero errno positive same.symm)
  | immediateElapsed immediate =>
    rcases immediate_has_clock_evidence order immediate with early | later | carried
    · exact Or.inl early
    · exact Or.inr (Or.inl later)
    · exact Or.inr (Or.inr (Or.inl carried))
  | timerElapsed due serviceTick armed ordered activated =>
    obtain ⟨service, elapsed⟩ := timer_origin_certified armed ordered activated
    exact Or.inr (Or.inr (Or.inr ⟨due, serviceTick, armed, service, elapsed⟩))
  | socket revents ready reply valid => exact False.elim (receive_ne_expiry valid same.symm)
  | selectedSocket due armed reply valid => exact False.elim (receive_ne_expiry valid same.symm)

end Discv5.ShellReceive.MacOS
