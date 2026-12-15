import Proofs.Discv5ShellReceiveMacOSX86NativePoll

namespace Discv5.ShellReceive.MacOS
open Discv5.ShellReceive (Event ReceiveReply ReceiveRequest validError received)
open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult pollCompletion poll_completion)
open MacOSWait (WaitPlan)

inductive Exit where
  | returned (event : Event)
  | pending
  | canceled

/-- Single-descriptor poll has either a zero timeout for an already elapsed
deadline, or no timeout when the raw epoch cannot reach the deadline.
Both routes retain socket priority. -/
inductive SocketPoll (plan : WaitPlan) where
  | error (errno : UInt32) (positive : validError .macos errno)
  | ready (flags : UInt16) (nonzero : flags ≠ 0)
  | timeout (immediate : plan = .immediate)
  | pending
  | canceled

inductive TimedCall (origin due : Nat) where
  | noQueue (errno : UInt32) (positive : validError .macos errno)
  | registerError (errno : UInt32) (positive : validError .macos errno)
  | receiveCanceledAfterPoll (socket queue : BitVec 16) (ready : socket ≠ 0)
  | receiveCanceledAfterSelect (flags : BitVec 16) (nonzero : flags ≠ 0) (notReadable : flags ≠ 1)
      (timerReady : Bool)
  | poll (poll : PairPollResult due origin)
      (terminal : match poll with | .unreliableQueue .. => False | _ => True)
  | selected (flags : BitVec 16) (nonzero : flags ≠ 0) (notReadable : flags ≠ 1)
      (select : SelectCompletion due origin)

inductive Calls (origin : Nat) : WaitPlan → Type where
  | immediate (poll : SocketPoll .immediate) : Calls origin .immediate
  | unarmed (poll : SocketPoll .infinite) : Calls origin .infinite
  | timer (due : Nat) (calls : TimedCall origin due) : Calls origin (.timer due)
  | receiveCanceledAfterSingle (plan : WaitPlan) (single : plan = .immediate ∨ plan = .infinite)
      (flags : UInt16) (ready : flags ≠ 0) : Calls origin plan

def finishOption (event : Option Event) (otherwise : Exit) : Exit :=
  event.elim otherwise Exit.returned

def SocketPoll.finish (request : ReceiveRequest) (reply : ReceiveReply) :
    SocketPoll plan → Exit
  | .error errno _ => .returned (nativeIdle errno)
  | .ready .. => .returned (received .macos request reply)
  | .timeout .. => .returned (.idle 0)
  | .pending => .pending
  | .canceled => .canceled

def TimedCall.finish (request : ReceiveRequest) (reply : ReceiveReply) :
    TimedCall origin due → Exit
  | .noQueue errno _ | .registerError errno _ => .returned (nativeIdle errno)
  | .receiveCanceledAfterPoll .. | .receiveCanceledAfterSelect .. => .canceled
  | .poll p _ => match p with
    | .canceled => .canceled
    | _ => finishOption (pollCompletion p request reply) .pending
  | .selected _ _ _ s => match s with
    | .canceled => .canceled
    | _ => finishOption (selectCompletion s request reply) .pending

def Calls.finish (request : ReceiveRequest) (reply : ReceiveReply) : Calls origin plan → Exit
  | .immediate poll | .unarmed poll => poll.finish request reply
  | .timer _ calls => calls.finish request reply
  | .receiveCanceledAfterSingle .. => .canceled

theorem SocketPoll.refines (request : ReceiveRequest) (reply : ReceiveReply)
    (valid : reply.Valid .macos request) (poll : SocketPoll plan)
    (finished : poll.finish request reply = .returned event) :
    Completion request plan origin event := by
  cases poll with
  | error errno positive => cases finished; exact .pollError errno positive
  | ready bits nonzero => cases finished; exact .socket bits nonzero reply valid
  | timeout immediate => cases finished; exact .immediateElapsed immediate
  | pending | canceled => cases finished

theorem TimedCall.refines (request : ReceiveRequest) (reply : ReceiveReply)
    (valid : reply.Valid .macos request) (calls : TimedCall origin due)
    (finished : calls.finish request reply = .returned event) :
    Completion request (.timer due) origin event := by
  cases calls with
  | noQueue errno positive => cases finished; exact .allocationError due rfl errno positive
  | registerError errno positive => cases finished; exact .registrationError due rfl errno positive
  | receiveCanceledAfterPoll | receiveCanceledAfterSelect => cases finished
  | poll poll terminal =>
    cases poll with
    | error errno positive =>
      cases finished
      exact poll_completion (.error errno positive) request reply valid rfl
    | socket flags queue ready =>
      cases finished
      exact poll_completion (.socket flags queue ready) request reply valid rfl
    | elapsed tick ordered active =>
      cases finished
      exact poll_completion (.elapsed tick ordered active) request reply valid rfl
    | unreliableQueue => exact False.elim terminal
    | pending | canceled => cases finished
  | selected _ _ _ selected =>
    cases selected with
    | allocationError errno positive =>
      cases finished
      exact selected_completion (.allocationError errno positive) request reply valid rfl
    | error errno positive =>
      cases finished
      exact selected_completion (.error errno positive) request reply valid rfl
    | socket timerActive =>
      cases finished
      exact selected_completion (.socket timerActive) request reply valid rfl
    | queue tick ordered active =>
      cases finished
      exact selected_completion (.queue tick ordered active) request reply valid rfl
    | pending | canceled => cases finished

theorem Calls.refines (request : ReceiveRequest) (reply : ReceiveReply)
    (valid : reply.Valid .macos request) (calls : Calls origin plan)
    (finished : calls.finish request reply = .returned event) :
    Completion request plan origin event := by
  cases calls with
  | immediate poll => exact SocketPoll.refines request reply valid poll finished
  | unarmed poll => exact SocketPoll.refines request reply valid poll finished
  | timer _ wait => exact TimedCall.refines request reply valid wait finished
  | receiveCanceledAfterSingle => cases finished

end Discv5.ShellReceive.MacOS
