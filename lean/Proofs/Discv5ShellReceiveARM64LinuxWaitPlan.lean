import Proofs.Discv5ShellReceiveARM64LinuxWaitFinish

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.Linux (Completion)

inductive Receipt
  | clock (completion : Completion)
  | poll (completion : PollCompletion)
  | receive (completion : ReceiveCompletion)

def Effect.receipt : Effect → Receipt
  | .clock c => .clock c
  | .poll _ c => .poll c
  | .receive _ c => .receive c

def WaitPlan.receipts {socket deadline first primary outcome}
    (plan : WaitPlan socket deadline first primary outcome) : List Receipt :=
  match plan with
  | .terminal _ => [.clock first, .poll primary]
  | .confirm _ _ second _ _ => [.clock first, .poll primary, .clock second]
  | .fallback _ _ second _ _ next _ => [.clock first, .poll primary, .clock second, .poll next]

def Delivery.receipts {socket outcome} (delivery : Delivery socket outcome) : List Receipt :=
  match delivery with
  | .idle _ => []
  | .receive c _ => [.receive c]

def Exchange.Accepts {socket deadline} (native : Exchange socket deadline) (effects : List Effect) : Prop :=
  effects.map Effect.receipt = native.waits.receipts ++ native.delivery.receipts

theorem WaitPlan.receiptBound {socket deadline first primary outcome}
    (plan : WaitPlan socket deadline first primary outcome) : plan.receipts.length ≤ 4 := by
  cases plan <;> simp [receipts]

theorem Delivery.receiptBound {socket outcome} (result : Delivery socket outcome) :
    result.receipts.length ≤ 1 := by
  cases result <;> simp [receipts]

theorem Exchange.receiptBound {socket deadline} {native : Exchange socket deadline} {effects : List Effect}
    (accepted : native.Accepts effects) : effects.length ≤ 5 := by
  have lengths := congrArg List.length accepted
  simp only [List.length_map, List.length_append] at lengths
  have waiting := native.waits.receiptBound
  have data := native.delivery.receiptBound
  omega

private theorem complete_poll_trap {table socket deadline s t} (e : Entry table socket deadline s)
    (start : Cursor s t pollSlot) (number : t.readReg64 (.gpr 8) = 73)
    (record : t.readReg64 .x0 = localBase s + (200 : Address))
    (intervalPtr : t.readReg64 .x2 = 0 ∨ t.readReg64 .x2 = localBase s + (208 : Address))
    (completion : PollCompletion) (interval : Interval)
    (receipt : PollReceipt ⟨socket, interval⟩ completion)
    (last : completion.reply = .timedOut → t.readReg64 (.gpr 22) = 0) :
    ∃ trace u, Replay s t trace [.poll (pollCall t) completion] u ∧
      trace.length ≤ 7 ∧ Cursor s u (pollResult completion.reply).slot ∧
      (pollResult completion.reply).Regs u := by
  obtain ⟨native, resumed⟩ := retire_poll_cursor e start number record intervalPtr completion
  obtain ⟨trace, u, branch, len, next, regs⟩ := terminal_poll e resumed completion interval rfl receipt last
  refine ⟨_, u, native.append branch, ?_, next, regs⟩
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

private theorem infinite_cannot_expire {socket : Socket} {c : PollCompletion}
    (receipt : PollReceipt ⟨socket, .infinite⟩ c) (expired : c.reply = .timedOut) : False := by
  have valid := receipt.reply
  rw [expired] at valid
  obtain ⟨ms, impossible⟩ := valid
  cases impossible

private theorem poll_saved_millis (socket : Socket) (setup : State) :
    (readyPoll socket setup).readReg64 (.gpr 22) = setup.readReg64 (.gpr 22) := rfl

private theorem initial_wait_terminal {table socket deadline s} (e : Entry table socket deadline s)
    (first : Completion) (primary : PollCompletion)
    (receipt : PollReceipt ⟨socket, .finite (requestedMillis deadline first)⟩ primary)
    (done : primary.reply = .timedOut → requestedMillis deadline first = 0) :
    ∃ trace u call, Replay s s trace [.clock first, .poll call primary] u ∧
      trace.length ≤ 54 ∧ Cursor s u (pollResult primary.reply).slot ∧ (pollResult primary.reply).Regs u := by
  obtain ⟨pre, path, before, pending, args, left⟩ := first_wait_pending e first
  have number := congrArg PollCall.number args
  have fd := congrArg PollCall.fds args
  have timer := congrArg PollCall.timeout args
  have zero (expired : primary.reply = .timedOut) :
      (readyPoll socket (firstPollSetup first s deadline)).readReg64 (.gpr 22) = 0 :=
    (poll_saved_millis _ _).trans (left.trans (congrArg (BitVec.ofNat 64) (done expired)))
  obtain ⟨post, u, delivery, after, state, regs⟩ := complete_poll_trap e pending number fd
    (.inr timer) primary (.finite (requestedMillis deadline first)) receipt zero
  refine ⟨_, u, _, path.append delivery, ?_, state, regs⟩
  simp only [List.length_append]
  omega

private theorem confirm_wait_terminal {table socket deadline s t} (e : Entry table socket deadline s)
    (at36 : Cursor s t 36) (second : Completion)
    (finished : deadline.toNat ≤ (observedClock second.reply).encoded.toNat) :
    ∃ trace u, Replay s t trace [.clock second] u ∧ trace.length ≤ 22 ∧
      Cursor s u (WaitResult.idle 0).slot ∧ (WaitResult.idle 0).Regs u := by
  obtain ⟨mid, sampled, l₂, at40, actual⟩ := confirm_cursor e at36 second
  have reached := actual.trans (decide_eq_true finished)
  obtain ⟨post, idle, l₃, state⟩ := confirmed_idle e at40 reached
  refine ⟨_, _, sampled.append idle, ?_, state, rfl⟩
  simp only [List.length_append, l₃]
  omega

private theorem fallback_wait_tail {table socket deadline s t} (e : Entry table socket deadline s)
    (at36 : Cursor s t 36) (second : Completion)
    (ahead : (observedClock second.reply).encoded.toNat < deadline.toNat) :
    ∃ trace u, Replay s t trace [.clock second] u ∧ trace.length ≤ 34 ∧ Cursor s u pollSlot ∧
      pollCall u = ⟨73, localBase s + 200, 1, 0, 0, 8, socket.descriptor.toBitVec.truncate 32, 1, none⟩ := by
  obtain ⟨mid, sampled, l₂, at40, actual⟩ := confirm_cursor e at36 second
  have notReached := actual.trans (decide_eq_false (Nat.not_le.mpr ahead))
  obtain ⟨back, waiting, l₃, trap, arguments⟩ := second_wait_pending e at40 notReached
  refine ⟨_, _, sampled.append waiting, ?_, trap, arguments⟩
  simp only [List.length_append, l₃]
  omega

theorem wait_plan {table socket deadline s result} (e : Entry table socket deadline s)
    (first : Completion) (primary : PollCompletion)
    (receipt : PollReceipt ⟨socket, .finite (requestedMillis deadline first)⟩ primary)
    (plan : WaitPlan socket deadline first primary result) :
    ∃ trace effects u, Replay s s trace effects u ∧
      trace.length ≤ 94 ∧ Cursor s u result.slot ∧ result.Regs u ∧
      effects.map Effect.receipt = plan.receipts := by
  cases plan with
  | terminal done =>
    obtain ⟨trace, u, call, path, bound, state, regs⟩ := initial_wait_terminal e first primary receipt done
    exact ⟨trace, _, u, path, by omega, state, regs, rfl⟩
  | confirm positive expired second real finished =>
    obtain ⟨pre, polled, l₁, at36⟩ := positive_poll_timeout e first primary receipt positive expired
    obtain ⟨tail, u, confirmed, count, state, regs⟩ := confirm_wait_terminal e at36 second finished
    refine ⟨_, _, u, polled.append confirmed, ?_, state, regs, rfl⟩
    simp only [List.length_append]
    omega
  | fallback positive expired second real ahead next valid =>
    obtain ⟨pre, polled, l₁, at36⟩ := positive_poll_timeout e first primary receipt positive expired
    obtain ⟨mid, waiting, sampled, l₂, trap, args⟩ := fallback_wait_tail e at36 second ahead
    have number := congrArg PollCall.number args
    have fd := congrArg PollCall.fds args
    have timer := congrArg PollCall.timeout args
    obtain ⟨back, u, dispatched, l₄, state, regs⟩ := complete_poll_trap e trap number fd (.inl timer)
      next .infinite valid (fun expired => (infinite_cannot_expire valid expired).elim)
    refine ⟨_, _, u, (polled.append sampled).append dispatched, ?_, state, regs, rfl⟩
    simp only [List.length_append]
    omega

theorem fallback_wait_pending {table socket deadline s} (e : Entry table socket deadline s)
    (first : Completion) (primary : PollCompletion)
    (receipt : PollReceipt ⟨socket, .finite (requestedMillis deadline first)⟩ primary)
    (positive : 0 < requestedMillis deadline first) (expired : primary.reply = .timedOut)
    (second : Completion) (confirmation : ConfirmReceipt deadline first second)
    (ahead : (observedClock second.reply).encoded.toNat < deadline.toNat) :
    ∃ u trace call, Replay s s trace
      [.clock first, .poll call primary, .clock second] u ∧
      trace.length ≤ 87 ∧ Cursor s u pollSlot ∧ (pollCall u).timeout = 0 ∧
      LinuxWait.Saturated confirmation.samples.waitEntryHostNs
        (LinuxWait.relativeNs deadline (observedClock first.reply)) := by
  obtain ⟨pre, polled, l₁, at36⟩ := positive_poll_timeout e first primary receipt positive expired
  obtain ⟨tail, u, sampled, l₂, trap, arguments⟩ := fallback_wait_tail e at36 second ahead
  have firstAhead : (observedClock first.reply).encoded.toNat < deadline.toNat := by
    unfold requestedMillis remaining at positive
    omega
  refine ⟨_, _, _, polled.append sampled, ?_, trap,
    congrArg PollCall.timeout arguments,
    LinuxWait.early_expiry_is_saturated confirmation.reads firstAhead confirmation.elapsed ahead⟩
  simp only [List.length_append]
  omega

end Discv5.ShellReceive.ARM64.Linux
