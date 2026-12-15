import Proofs.Discv5ShellReceiveMacOSSelectCompletion

namespace Discv5.ShellReceive.MacOS
open MacOSAbsoluteClock (modulus)

inductive TimerState where
  | vacant
  | enqueued (due generation : Nat)
  | active (due generation checkTick : Nat)
  | detached
  deriving DecidableEq

/-- Registration creates the single EVFILT_TIMER knote on a private queue.
XNU either activates an already due timer during registration, or submits a
continuous-domain thread call. Activation by that call requires the matching
generation plus a continuous-clock check at or beyond its soft deadline.
The check precedes the callback and can be in an earlier scalar clock epoch
than the later poll/select return. Closing the queue discards either state. -/
inductive TimerTransition (origin : Nat) : TimerState → TimerState → Prop
  | register (due gen : Nat) (nonzero : due ≠ 0) :
      TimerTransition origin .vacant (.enqueued due gen)
  | registerReady (due gen tick : Nat) (ordered : origin ≤ tick)
      (elapsed : due ≤ tick % modulus) :
      TimerTransition origin .vacant (.active due gen tick)
  | dispatch (due gen tick : Nat) (ordered : origin ≤ tick)
      (elapsed : due ≤ tick % modulus) :
      TimerTransition origin (.enqueued due gen) (.active due gen tick)
  | close (timer : TimerState) :
      TimerTransition origin timer .detached

def TimerState.ActivationValid (origin : Nat) : TimerState → Prop
  | .active due _ checkTick => origin ≤ checkTick ∧ due ≤ checkTick % modulus
  | _ => True

theorem timer_transition_keeps_activation {origin : Nat} {before after : TimerState}
    (transition : TimerTransition origin before after) : after.ActivationValid origin := by
  cases transition with
  | register => trivial
  | registerReady _ _ _ ordered elapsed | dispatch _ _ _ ordered elapsed => exact ⟨ordered, elapsed⟩
  | close => trivial

def TimerState.isReadable : TimerState → Bool
  | .active .. => true
  | _ => false

inductive TimerState.Due (due : Nat) : TimerState → Prop
  | queued (gen : Nat) : TimerState.Due due (.enqueued due gen)
  | active (gen tick : Nat) : TimerState.Due due (.active due gen tick)

theorem queue_readability_certified {origin due : Nat} {timer : TimerState}
    (assigned : timer.Due due) (valid : timer.ActivationValid origin)
    (readable : timer.isReadable = true) :
    ∃ tick, origin ≤ tick ∧ due ≤ tick % modulus := by
  cases assigned with
  | queued gen => cases readable
  | active gen tick => exact ⟨tick, valid⟩

noncomputable def selectFromArmedQueue {origin due : Nat} {timer : TimerState}
    (assigned : timer.Due due) (valid : timer.ActivationValid origin)
    (readable : timer.isReadable = true) : SelectCompletion due origin := by
  let tick := Classical.choose (queue_readability_certified assigned valid readable)
  have h := Classical.choose_spec (queue_readability_certified assigned valid readable)
  exact .queue tick h.1 h.2

end Discv5.ShellReceive.MacOS
