import Proofs.Discv5ShellReceiveX86_64WindowsEvent
import Proofs.Discv5ShellReceiveWindowsReceipts
import Proofs.Discv5ShellReceiveX86_64WindowsDeterminism

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.ShellReceive.WindowsBoundary WindowsWait
set_option linter.unusedSimpArgs false

open Discv5.ShellNow.X86_64.Windows (Completion)

def rawClock (c : Completion) : UInt64 := UInt64.ofBitVec c.value

/-- A completed exchange pairs the precise native receipts with the causal
reference operations. The native argument obligations retain each selected
poll and receive call's actual arguments. -/
inductive Exchange (socket : Socket) (deadline : UInt64) :
    List (Effect socket) → List Receipt → Prop
  | timeout (first pollRegisters confirmation : Completion) (poll : PollCall)
      (arguments : poll.arguments socket (firstInterval deadline first)) :
      Exchange socket deadline
        (.clock first :: .poll poll .timedOut pollRegisters ::
          if firstInterval deadline first = 0 then [] else [.clock confirmation])
        (clockReceipt (rawClock first) :: pollReceipt socket deadline (rawClock first) .timedOut ::
          if firstInterval deadline first = 0 then [] else [clockReceipt (rawClock confirmation)])
  | pollError (first pollRegisters errorRegisters : Completion) (poll : PollCall)
      (arguments : poll.arguments socket (firstInterval deadline first))
      (errno : UInt32) (valid : validError .windows errno) (flags : Option (BitVec 16)) :
      Exchange socket deadline
        [.clock first, .poll poll (.failed errno valid flags) pollRegisters, .lastError errno errorRegisters]
        [clockReceipt (rawClock first), pollReceipt socket deadline (rawClock first) (.failed errno valid flags),
          errorReceipt errno valid]
  | receiveSuccess (first pollRegisters receiveRegisters : Completion) (poll : PollCall) (recv : ReceiveCall)
      (pollArgs : poll.arguments socket (firstInterval deadline first)) (recvArgs : recv.arguments socket)
      (flags : BitVec 16) (nonzero : flags ≠ 0) (c : ReceiveCompletion socket)
      (dg : Datagram) (success : c.reply = .transferred dg) :
      Exchange socket deadline
        [.clock first, .poll poll (.signaled flags nonzero) pollRegisters, .receive recv c receiveRegisters]
        [clockReceipt (rawClock first), pollReceipt socket deadline (rawClock first) (.signaled flags nonzero),
          WindowsWait.ReceiveCompletion.receipt c]
  | receiveError (first pollRegisters receiveRegisters errorRegisters : Completion)
      (poll : PollCall) (recv : ReceiveCall)
      (pollArgs : poll.arguments socket (firstInterval deadline first)) (recvArgs : recv.arguments socket)
      (flags : BitVec 16) (nonzero : flags ≠ 0) (c : ReceiveCompletion socket)
      (errno : UInt32) (failure : c.lastError = some errno) :
      Exchange socket deadline
        [.clock first, .poll poll (.signaled flags nonzero) pollRegisters, .receive recv c receiveRegisters,
          .lastError errno errorRegisters]
        [clockReceipt (rawClock first), pollReceipt socket deadline (rawClock first) (.signaled flags nonzero),
          WindowsWait.ReceiveCompletion.receipt c, errorReceipt errno (c.lastError_valid failure)]

theorem firstInterval_receipt (deadline : UInt64) (first : Completion) :
    firstInterval deadline first = interval deadline (milliseconds (rawClock first)) := rfl

theorem Exchange.execution {socket deadline effects receipts}
    (exchange : Exchange socket deadline effects receipts) :
    ∃ result, Execution socket deadline .firstClock receipts (.returned result) := by
  cases exchange with
  | timeout first pollRegs confirmation poll args =>
      rw [firstInterval_receipt]
      exact ⟨_, pollTimeoutExecution socket deadline (rawClock first) (rawClock confirmation)⟩
  | pollError first pollRegs errorRegs poll args errno valid flags =>
      exact ⟨_, pollErrorExecution socket deadline (rawClock first) errno valid flags⟩
  | receiveSuccess first pollRegs recvRegs poll recv pollArgs recvArgs flags nz c dg success =>
      have rest : WindowsWait.ReceiveCompletion.errorReceipts c = [] := by
        have none : c.lastError = none := by simp only [ReceiveCompletion.lastError, success]
        unfold WindowsWait.ReceiveCompletion.errorReceipts
        split
        · rfl
        · rename_i value present
          rw [none] at present
          cases present
      have execution := receiveExecution deadline (rawClock first) flags nz c
      rw [rest] at execution
      exact ⟨_, execution⟩
  | receiveError first pollRegs recvRegs errorRegs poll recv pollArgs recvArgs flags nz c errno failure =>
      have rest : WindowsWait.ReceiveCompletion.errorReceipts c =
          [errorReceipt errno (c.lastError_valid failure)] := by
        unfold WindowsWait.ReceiveCompletion.errorReceipts
        split
        · rename_i missing
          rw [failure] at missing
          cases missing
        · rename_i value present
          rw [failure] at present
          cases present
          rfl
      have execution := receiveExecution deadline (rawClock first) flags nz c
      rw [rest] at execution
      exact ⟨_, execution⟩

/-- The witness is a native execution to the caller and a reference
execution with the same boundary operations and final event. -/
def Refines (g : Discv5.ShellNow.X86_64.Windows.Grants) (api : APIs) (owner : Cpu)
    (socket : Socket) (deadline : UInt64) (result : Event)
    (effects : List (Effect socket)) : Prop :=
  ∃ out trace receipts,
    Replay g api owner socket owner none trace effects out none ∧
    Exchange socket deadline effects receipts ∧
    Execution socket deadline .firstClock receipts (.returned result) ∧
    trace.length ≤ 120 ∧ Returned owner out ∧ EventImage owner out result

theorem refines_poll_error {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (first pollRegs errorRegs : Completion)
    (errno : UInt32) (valid : validError .windows errno) (flags : Option (BitVec 16)) :
    ∃ poll, Refines g api owner socket deadline (.idle (UInt64.ofNat errno.toNat))
      [.clock first, .poll poll (.failed errno valid flags) pollRegs, .lastError errno errorRegs] := by
  obtain ⟨out, trace, poll, native, args, bound, returned, size, tag, diagnostic⟩ :=
    execute_poll_failure entry first errno valid flags pollRegs errorRegs
  have encoded : (UInt64.ofNat errno.toNat).toBitVec = errno.toBitVec.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    simp
  exact ⟨poll, out, trace, _, native, .pollError first pollRegs errorRegs poll args errno valid flags,
    pollErrorExecution socket deadline (rawClock first) errno valid flags,
    by omega, returned, size, tag, diagnostic.trans encoded.symm⟩

theorem refines_timeout {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (first pollRegs confirmation : Completion) :
    ∃ poll, Refines g api owner socket deadline
      (.idle (if firstInterval deadline first = 0 ∨ deadline.toNat ≤
        (milliseconds (rawClock confirmation)).toNat then 0 else retryError))
      (.clock first :: .poll poll .timedOut pollRegs ::
        if firstInterval deadline first = 0 then [] else [.clock confirmation]) := by
  obtain ⟨out, trace, poll, native, args, bound, returned, size, tag, diagnostic⟩ :=
    execute_poll_timeout entry first pollRegs confirmation
  have execution := pollTimeoutExecution socket deadline (rawClock first) (rawClock confirmation)
  rw [← firstInterval_receipt] at execution
  refine ⟨poll, out, trace, _, native, .timeout first pollRegs confirmation poll args,
    execution, by omega, returned, size, tag, ?_⟩
  change _ = (if _ then (0 : UInt64) else retryError).toBitVec
  rw [diagnostic]
  let due : Prop := firstInterval deadline first = 0 ∨
    deadline.toNat ≤ (milliseconds (rawClock confirmation)).toNat
  change (if due then 0 else 1237) = (if due then (0 : UInt64) else retryError).toBitVec
  split <;> rfl

theorem refines_receive_success {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (first pollRegs : Completion)
    (flags : BitVec 16) (nonzero : flags ≠ 0) :
    ∃ poll call, (∃ pre, Replay g api owner socket owner none pre
      [.clock first, .poll poll (.signaled flags nonzero) pollRegs] call none ∧ call.rip = api.receive) ∧
      ∀ (recvRegs : Completion) (c : ReceiveCompletion socket) (dg : Datagram),
      c.reply = .transferred dg → receiveSenderValid call c →
      Refines g api owner socket deadline (received .windows (receiveRequest socket) c.reply)
        [.clock first, .poll poll (.signaled flags nonzero) pollRegs, .receive (receiveCall call) c recvRegs] := by
  obtain ⟨poll, call, pollArgs, prefixProof, run⟩ := execute_receive_event entry first pollRegs flags nonzero
  refine ⟨poll, call, prefixProof, ?_⟩
  intro recvRegs c dg success sender
  obtain ⟨out, trace, native, recvArgs, bound, returned, image⟩ := run recvRegs c dg success sender
  have noError : c.lastError = none := by simp only [ReceiveCompletion.lastError, success]
  have rest : WindowsWait.ReceiveCompletion.errorReceipts c = [] := by
    unfold WindowsWait.ReceiveCompletion.errorReceipts
    split
    · rfl
    · rename_i e present
      rw [noError] at present
      cases present
  have execution := receiveExecution deadline (rawClock first) flags nonzero c
  rw [rest] at execution
  exact ⟨out, trace, _, native, .receiveSuccess first pollRegs recvRegs poll (receiveCall call)
    pollArgs recvArgs flags nonzero c dg success, execution, bound, returned, image⟩

theorem refines_receive_error {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (first pollRegs recvRegs errorRegs : Completion)
    (flags : BitVec 16) (nonzero : flags ≠ 0) (c : ReceiveCompletion socket) {errno : UInt32}
    (failure : c.lastError = some errno) :
    ∃ poll recv, Refines g api owner socket deadline (received .windows (receiveRequest socket) c.reply)
      [.clock first, .poll poll (.signaled flags nonzero) pollRegs, .receive recv c recvRegs,
        .lastError errno errorRegs] := by
  obtain ⟨out, trace, poll, recv, native, pollArgs, recvArgs, bound, returned, size, tag, diagnostic⟩ :=
    execute_receive_failure entry first pollRegs recvRegs errorRegs flags nonzero c failure
  have rest : WindowsWait.ReceiveCompletion.errorReceipts c = [errorReceipt errno (c.lastError_valid failure)] := by
    unfold WindowsWait.ReceiveCompletion.errorReceipts
    split
    · rename_i missing
      rw [failure] at missing
      cases missing
    · rename_i e present
      rw [failure] at present
      cases present
      rfl
  have execution := receiveExecution deadline (rawClock first) flags nonzero c
  rw [rest] at execution
  refine ⟨poll, recv, out, trace, _, native, .receiveError first pollRegs recvRegs errorRegs poll recv
    pollArgs recvArgs flags nonzero c errno failure, execution, by omega, returned, ?_⟩
  have eventResult : received .windows (receiveRequest socket) c.reply = .idle (UInt64.ofNat errno.toNat) := by
    cases reply : c.reply with
    | transferred dg =>
        simp only [ReceiveCompletion.lastError, reply] at failure
        cases failure
    | oversized dg =>
        simp only [ReceiveCompletion.lastError, reply, Option.some.injEq] at failure
        rw [← failure]
        rfl
    | failed e writes =>
        simp only [ReceiveCompletion.lastError, reply, Option.some.injEq] at failure
        rw [← failure]
        rfl
  rw [eventResult]
  have encoded : (UInt64.ofNat errno.toNat).toBitVec = errno.toBitVec.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    simp
  exact ⟨size, tag, diagnostic.trans encoded.symm⟩


theorem Exchange.nativeBound {socket deadline effects receipts} (exchange : Exchange socket deadline effects receipts) :
    effects.length ≤ 4 := by
  cases exchange with
  | timeout =>
      simp only [List.length_cons]
      split <;> simp
  | pollError | receiveSuccess | receiveError => simp

theorem Refines.finished {g api table owner socket deadline result effects out trace actual final}
    (entry : Entry g api table socket deadline owner)
    (spec : Refines g api owner socket deadline result effects)
    (run : Replay g api owner socket owner none trace actual out final)
    (atReturn : out.rip = resume owner)
    (inputs : actual.map Effect.input = effects.map Effect.input) :
    ∃ receipts, Exchange socket deadline actual receipts ∧
      Execution socket deadline .firstClock receipts (.returned result) ∧
      Returned owner out ∧ EventImage owner out result ∧ final = none ∧
      Owns table socket ∧ actual.length ≤ 4 ∧
      (result = .idle 0 → SamplesDeadline deadline receipts) := by
  obtain ⟨target, expectedTrace, receipts, replay, exchange, execution, bound, ret, image⟩ := spec
  obtain ⟨rfl, _, rfl, cleared⟩ := replay.finished_unique entry ret.pc run atReturn inputs
  refine ⟨receipts, exchange, execution, ret, image, cleared, entry.owns, exchange.nativeBound, ?_⟩
  intro zero
  subst result
  exact idleZeroConfirmed execution

theorem Entry.other_descriptor {g api table owner socket deadline}
    (entry : Entry g api table socket deadline owner) (fd : UInt64) (identity : Option Nat)
    (apart : fd ≠ socket.descriptor) :
    Entry g api (fun k => if k = fd then identity else table k) socket deadline owner := by
  have owns := entry.owns
  refine { entry with owns := ?_ }
  simpa only [Owns, if_neg (Ne.symm apart)] using owns


theorem Refines.prefix_bound {g api table owner socket deadline result effects mid pre used remaining pending}
    (entry : Entry g api table socket deadline owner)
    (spec : Refines g api owner socket deadline result effects)
    (run : Replay g api owner socket owner none pre used mid pending)
    (inputs : effects.map Effect.input = used.map Effect.input ++ remaining) :
    pre.length ≤ 120 ∧ used.length ≤ 4 := by
  obtain ⟨target, trace, receipts, replay, exchange, execution, count, ret, image⟩ := spec
  obtain ⟨suffix, rest, observationSplit, effectSplit, _, _⟩ :=
    run.extend entry replay inputs ret.pc
  have effectBound := exchange.nativeBound
  rw [observationSplit] at count
  rw [effectSplit] at effectBound
  simp only [List.length_append] at count effectBound
  omega

end Discv5.ShellReceive.X86_64.Windows
