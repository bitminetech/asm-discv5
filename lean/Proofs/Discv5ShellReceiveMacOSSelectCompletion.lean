import Proofs.Discv5ShellReceiveMacOSSelect

namespace Discv5.ShellReceive.MacOS
open Discv5.ShellReceive (Event ReceiveRequest ReceiveReply validError received)
open MacOSWait (WaitPlan)

inductive SelectCompletion (due origin : Nat) where
  | allocationError (errno : UInt32) (positive : validError .macos errno)
  | error (errno : UInt32) (positive : validError .macos errno)
  | socket (timerActive : Bool)
  | queue (serviceTick : Nat) (ordered : origin ≤ serviceTick)
      (activated : due ≤ serviceTick % MacOSAbsoluteClock.modulus)
  | pending
  | canceled

/-- Select has a null timeout and only the two owned descriptor bits.
The readiness result carries the returned socket bit even when both FDs
are ready. The single other descriptor is the timer queue. -/
def selectCompletion {due origin : Nat} (native : SelectCompletion due origin)
    (request : ReceiveRequest) (reply : ReceiveReply) : Option Event :=
  match native with
  | .allocationError errno _ | .error errno _ => some (nativeIdle errno)
  | .socket .. => some (received .macos request reply)
  | .queue .. => some (.idle 0)
  | .pending | .canceled => none

theorem selected_completion {due origin : Nat} (native : SelectCompletion due origin)
    (request : ReceiveRequest) (reply : ReceiveReply) (valid : reply.Valid .macos request)
    {event : Event} (returned : selectCompletion native request reply = some event) :
    Completion request (.timer due) origin event := by
  cases native with
  | allocationError e positive =>
    cases returned
    exact .selectAllocationError due rfl e positive
  | error e positive =>
    cases returned
    exact .selectError due rfl e positive
  | socket both =>
    cases returned
    exact .selectedSocket due rfl reply valid
  | queue tick ordered active =>
    cases returned
    exact .timerElapsed due tick rfl ordered active
  | pending | canceled => cases returned

theorem select_socket_precedes_timer {due origin : Nat} (request : ReceiveRequest)
    (reply : ReceiveReply) :
    selectCompletion (due := due) (origin := origin) (.socket true) request reply =
    selectCompletion (due := due) (origin := origin) (.socket false) request reply := rfl

end Discv5.ShellReceive.MacOS
