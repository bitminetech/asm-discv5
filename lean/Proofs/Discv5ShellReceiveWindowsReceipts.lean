import Models.Discv5ShellReceiveWindowsBoundary
import Proofs.Discv5ShellReceiveWindowsReference

namespace Discv5.ShellReceive.WindowsWait

open WindowsBoundary

def pollRequest (socket : Socket) (deadline raw : UInt64) : PollRequest :=
  ⟨socket, .finite (interval deadline (milliseconds raw))⟩

def receiveRequest (socket : Socket) : ReceiveRequest :=
  ⟨socket, packetCapacity, senderCapacity⟩

def clockReceipt (raw : UInt64) : Receipt := ⟨.clock, .clock raw⟩

def pollReceipt (socket : Socket) (deadline raw : UInt64) (result : PollCompletion) : Receipt :=
  ⟨.poll (pollRequest socket deadline raw), result.operationResult _⟩

def errorReceipt (e : UInt32) (valid : validError .windows e) : Receipt :=
  ⟨.lastError, .lastError e valid⟩

def ReceiveCompletion.receipt {socket : Socket} (c : ReceiveCompletion socket) : Receipt :=
  match h : c.reply with
  | .transferred dg =>
      have fit := c.valid
      have fits : dg.bytes.length ≤ packetCapacity := by
        rw [h] at fit
        exact fit rfl
      ⟨.receive (receiveRequest socket), .transferred _ dg fits⟩
  | .failed e writes =>
      ⟨.receive (receiveRequest socket), .receiveFailed _ (.failed e writes) (by trivial)
        (by simpa only [h] using c.valid)⟩
  | .oversized dg =>
      ⟨.receive (receiveRequest socket), .receiveFailed _ (.oversized dg) (by trivial)
        (by simpa only [h] using c.valid)⟩

theorem pollErrorExecution (socket : Socket) (deadline raw : UInt64) (e : UInt32)
    (valid : validError .windows e) (flags : Option (BitVec 16)) :
    Execution socket deadline .firstClock
      [clockReceipt raw, pollReceipt socket deadline raw (.failed e valid flags), errorReceipt e valid]
      (.returned (.idle (UInt64.ofNat e.toNat))) :=
  .next (.first raw) (.next (.pollFailed _) (.next (.lastPollError e valid) (.done _)))

theorem pollTimeoutExecution (socket : Socket) (deadline raw confirmation : UInt64) :
    Execution socket deadline .firstClock
      (clockReceipt raw :: pollReceipt socket deadline raw .timedOut ::
        if interval deadline (milliseconds raw) = 0 then [] else [clockReceipt confirmation])
      (.returned (.idle (if interval deadline (milliseconds raw) = 0 ∨
        deadline.toNat ≤ (milliseconds confirmation).toNat then 0 else retryError))) := by
  by_cases immediate : interval deadline (milliseconds raw) = 0
  · simp only [immediate, if_pos, true_or]
    exact .next (.first raw) (.next (.due (interval_zero.mp immediate)) (.done _))
  · simp only [immediate, false_or]
    have future : (milliseconds raw).toNat < deadline.toNat :=
      Nat.lt_of_not_ge (fun due => immediate (interval_zero.mpr due))
    exact .next (.first raw) (.next (.timeout future) (.next (.confirm confirmation) (.done _)))

def ReceiveCompletion.errorReceipts {socket : Socket} (c : ReceiveCompletion socket) : List Receipt :=
  match h : c.lastError with
  | none => []
  | some e => [errorReceipt e (c.lastError_valid h)]

theorem receiveExecution {socket : Socket} (deadline raw : UInt64) (flags : BitVec 16)
    (nonzero : flags ≠ 0) (c : ReceiveCompletion socket) :
    Execution socket deadline .firstClock
      (clockReceipt raw :: pollReceipt socket deadline raw (.signaled flags nonzero) ::
        ReceiveCompletion.receipt c :: ReceiveCompletion.errorReceipts c)
      (.returned (received .windows (receiveRequest socket) c.reply)) := by
  have nonzeroFlags : UInt16.ofBitVec flags ≠ 0 :=
    fun zero => nonzero (congrArg UInt16.toBitVec zero)
  refine .next (.first raw) (.next (.ready _ _ nonzeroFlags) ?_)
  obtain ⟨reply, valid, senderPatches, senderLength⟩ := c
  cases reply with
  | transferred dg =>
      exact .next (.transferred dg (valid rfl)) (.done _)
  | oversized dg =>
      exact .next (.receiveFailed _ (by trivial) valid)
        (.next (.lastReceiveError _ _ _ rfl) (.done _))
  | failed e writes =>
      exact .next (.receiveFailed _ (by trivial) valid)
        (.next (.lastReceiveError _ _ _ rfl) (.done _))

end Discv5.ShellReceive.WindowsWait
