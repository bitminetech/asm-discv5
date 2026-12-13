import Reference.Discv5ShellReceive

namespace Discv5.ShellReceive.WindowsWait

/-- The public clock child returns the integral millisecond value. -/
def milliseconds (raw : UInt64) : UInt64 :=
  raw / 10000

def interval (deadline sample : UInt64) : Nat :=
  min maxPollInterval (remaining deadline sample)

def retryError : UInt64 := 1237

theorem interval_fits (deadline sample : UInt64) :
    interval deadline sample ≤ 2147483647 :=
  Nat.min_le_left _ _

theorem interval_zero {deadline sample : UInt64} :
    interval deadline sample = 0 ↔ deadline.toNat ≤ sample.toNat := by
  unfold interval remaining maxPollInterval
  omega

inductive Operation
  | clock
  | poll (request : PollRequest)
  | receive (request : ReceiveRequest)
  | lastError

inductive Result : Operation → Type
  | clock (count100ns : UInt64) : Result .clock
  | timedOut (request : PollRequest) : Result (.poll request)
  | signaled (request : PollRequest) (revents : UInt16) (nonzero : revents ≠ 0) :
      Result (.poll request)
  | pollFailed (request : PollRequest) : Result (.poll request)
  | transferred (request : ReceiveRequest) (datagram : Datagram)
      (fits : datagram.bytes.length ≤ request.capacity) : Result (.receive request)
  | receiveFailed (request : ReceiveRequest) (reply : ReceiveReply)
      (failed : match reply with | .transferred _ => False | _ => True)
      (valid : reply.Valid .windows request) : Result (.receive request)
  | lastError (errno : UInt32) (valid : validError .windows errno) : Result .lastError

inductive Phase
  | firstClock
  | waiting (first : UInt64)
  | confirmClock
  | receiving
  | pollError
  | receiveError (reply : ReceiveReply)
  | returned (event : Event)

def Phase.operation (socket : Socket) (deadline : UInt64) : Phase → Option Operation
  | .firstClock | .confirmClock => some .clock
  | .waiting first => some (.poll ⟨socket, .finite (interval deadline first)⟩)
  | .receiving => some (.receive ⟨socket, packetCapacity, senderCapacity⟩)
  | .pollError | .receiveError _ => some .lastError
  | .returned _ => none

/-- Each operation is selected before its reply is available. The only
confirmation path is a positive wait that returned a native timer expiry. -/
inductive Step (socket : Socket) (deadline : UInt64) :
    Phase → (op : Operation) → Result op → Phase → Prop
  | first (raw : UInt64) :
      Step socket deadline .firstClock .clock (.clock raw) (.waiting (milliseconds raw))
  | due {first : UInt64} (arrived : deadline.toNat ≤ first.toNat) :
      Step socket deadline (.waiting first)
        (.poll ⟨socket, .finite (interval deadline first)⟩) (.timedOut _)
        (.returned (.idle 0))
  | timeout {first : UInt64} (future : first.toNat < deadline.toNat) :
      Step socket deadline (.waiting first)
        (.poll ⟨socket, .finite (interval deadline first)⟩) (.timedOut _)
        .confirmClock
  | ready (first : UInt64) (flags : UInt16) (nonzero : flags ≠ 0) :
      Step socket deadline (.waiting first)
        (.poll ⟨socket, .finite (interval deadline first)⟩)
        (.signaled _ flags nonzero) .receiving
  | pollFailed (first : UInt64) :
      Step socket deadline (.waiting first)
        (.poll ⟨socket, .finite (interval deadline first)⟩)
        (.pollFailed _) .pollError
  | confirm (raw : UInt64) :
      Step socket deadline .confirmClock .clock (.clock raw)
        (.returned (.idle (if deadline.toNat ≤ (milliseconds raw).toNat then 0 else retryError)))
  | transferred (dg : Datagram) (fits : dg.bytes.length ≤ packetCapacity) :
      Step socket deadline .receiving (.receive ⟨socket, packetCapacity, senderCapacity⟩)
        (.transferred _ dg fits)
        (.returned (received .windows ⟨socket, packetCapacity, senderCapacity⟩ (.transferred dg)))
  | receiveFailed (reply : ReceiveReply)
      (failed : match reply with | .transferred _ => False | _ => True)
      (valid : reply.Valid .windows ⟨socket, packetCapacity, senderCapacity⟩) :
      Step socket deadline .receiving (.receive ⟨socket, packetCapacity, senderCapacity⟩)
        (.receiveFailed _ reply failed valid) (.receiveError reply)
  | lastPollError (errno : UInt32) (valid : validError .windows errno) :
      Step socket deadline .pollError .lastError (.lastError errno valid)
        (.returned (.idle (UInt64.ofNat errno.toNat)))
  | lastReceiveError (reply : ReceiveReply) (errno : UInt32) (valid : validError .windows errno)
      (consistent : received .windows ⟨socket, packetCapacity, senderCapacity⟩ reply =
          .idle (UInt64.ofNat errno.toNat)) :
      Step socket deadline (.receiveError reply) .lastError (.lastError errno valid)
        (.returned (.idle (UInt64.ofNat errno.toNat)))

theorem step_operation {socket deadline before op result after}
    (step : Step socket deadline before op result after) :
    before.operation socket deadline = some op := by
  cases step <;> rfl

def Phase.rank : Phase → Nat
  | .firstClock => 4
  | .waiting _ => 3
  | .receiving => 2
  | .confirmClock | .pollError | .receiveError _ => 1
  | .returned _ => 0

theorem step_decreases {socket deadline before op result after}
    (step : Step socket deadline before op result after) : after.rank < before.rank := by
  cases step <;> simp [Phase.rank]

section Vectors

private def vectorSocket : Socket := ⟨7, 1⟩
private def vectorReceive : ReceiveRequest := ⟨vectorSocket, packetCapacity, senderCapacity⟩

example :
    Step vectorSocket 10 .confirmClock .clock (.clock 99999) (.returned (.idle 1237)) :=
  Step.confirm 99999

example :
    Step vectorSocket 10 .confirmClock .clock (.clock 100000) (.returned (.idle 0)) :=
  Step.confirm 100000

example :
    Step vectorSocket 10 (.waiting 10) (.poll ⟨vectorSocket, .finite 0⟩)
      (.timedOut _) (.returned (.idle 0)) :=
  Step.due (by decide)

example :
    Step vectorSocket 10 (.waiting 9) (.poll ⟨vectorSocket, .finite 1⟩)
      (.timedOut _) .confirmClock :=
  Step.timeout (by decide)

example :
    Step vectorSocket 10 .receiving (.receive vectorReceive)
      (.receiveFailed _ (.failed 10035 []) (by trivial) ⟨by unfold validError; decide, by simp⟩)
      (.receiveError (.failed 10035 [])) :=
  Step.receiveFailed (.failed 10035 []) (by trivial) ⟨by unfold validError; decide, by simp⟩

example :
    Step vectorSocket 10 (.receiveError (.failed 10035 [])) .lastError
      (.lastError 10035 (by unfold validError; decide)) (.returned (.idle 10035)) :=
  Step.lastReceiveError _ _ (by unfold validError; decide) rfl

example :
    Step vectorSocket 10 .pollError .lastError
      (.lastError 10038 (by unfold validError; decide)) (.returned (.idle 10038)) :=
  Step.lastPollError _ (by unfold validError; decide)

example (datagram : Datagram) :
    Step vectorSocket 10 (.receiveError (.oversized datagram)) .lastError
      (.lastError 10040 (by unfold validError; decide)) (.returned (.idle 10040)) :=
  Step.lastReceiveError _ _ (by unfold validError; decide) rfl

end Vectors

end Discv5.ShellReceive.WindowsWait
