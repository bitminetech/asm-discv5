import Requirements.Discv5ShellReceiveRISCV64LinuxNative

namespace Discv5.ShellReceive.RISCV64.Linux

open Discv5.Baseline
open Discv5.ShellNow.LinuxRISCV64 (ClockCompletion)

theorem received_ne_zero_idle (socket : Socket) (completion : ReceiveCompletion)
    (receipt : ReceiveReceipt socket completion) :
    received .linux ⟨socket, packetCapacity, senderCapacity⟩ completion.reply ≠ .idle 0 := by
  intro misreported
  have valid := receipt.reply
  cases h : completion.reply with
  | oversized p =>
    rw [h] at valid
    cases valid.1
  | transferred p =>
    rw [h, received] at misreported
    cases eq : Discv5.ShellEndpoint.reference p.sender with
    | mk status endpoint =>
      rw [eq] at misreported
      by_cases bad : status = 0
      · simp [bad, unsupportedFamily] at misreported
      · change status ≠ 0#64 at bad
        change (if status = 0#64 then _ else _) = _ at misreported
        rw [if_neg bad] at misreported
        cases misreported
  | failed errno writes =>
    rw [h] at valid misreported
    have neq := valid.1.1
    have eq := Event.idle.inj misreported
    have zero := congrArg UInt64.toNat eq
    have bound := UInt32.toNat_lt_size errno
    simp only [UInt64.toNat_ofNat] at zero
    change errno.toNat % UInt64.size = 0 at zero
    rw [Nat.mod_eq_of_lt (by change errno.toNat < 2^64; change errno.toNat < 2^32 at bound; omega)] at zero
    omega

theorem idle_zero_wait {socket result} (tail : Delivery socket result) (zero : tail.event = .idle 0) :
    result = .idle 0 := by
  cases tail with
  | idle errno =>
    have exactZero := Event.idle.inj zero
    subst errno
    rfl
  | receive c receipt =>
    exact (received_ne_zero_idle socket c receipt zero).elim

theorem poll_zero_is_timeout {socket interval c}
    (receipt : PollReceipt ⟨socket, interval⟩ c) (zero : pollResult c.reply = .idle 0) :
    c.reply = .timedOut := by
  have valid := receipt.reply
  cases h : c.reply with
  | timedOut => rfl
  | signaled bits => rw [h] at zero; cases zero
  | failed errno =>
    rw [h] at zero valid
    have value := congrArg UInt64.toNat (WaitResult.idle.inj zero)
    change errno.toNat % 2^64 = 0 at value
    have width := UInt32.toNat_lt_size errno
    change errno.toNat < 2^32 at width
    rw [Nat.mod_eq_of_lt (by omega)] at value
    have positive := valid.1
    omega

def WaitPlan.secondClock {socket deadline first primary result} :
    WaitPlan socket deadline first primary result → Option ClockCompletion
  | .terminal _ => none
  | .confirm _ _ c _ _ | .fallback _ _ c _ _ _ _ => some c

/-- A zero-errno idle event has a genuine clock sample at or beyond the
original uint64 deadline. Socket errors and kernel timer saturation cannot
masquerade as expiry. -/
theorem Exchange.zeroIdleReached {socket deadline} (native : Exchange socket deadline)
    (zero : native.delivery.event = .idle 0) :
    ∃ clock : ClockCompletion, ∃ value,
      clock.reply = .time value ∧
      deadline.toNat ≤ (observedClock clock.reply).encoded.toNat ∧
      (clock = native.first ∨ native.waits.secondClock = some clock) := by
  obtain ⟨first, live, primary, finite, outcome, plan, delivery⟩ := native
  have reachedWait := idle_zero_wait delivery zero
  cases plan with
  | terminal done =>
    have timed := poll_zero_is_timeout finite reachedWait
    have fits := done timed
    obtain ⟨value, sample⟩ := live
    refine ⟨first, value, sample, ?_, .inl rfl⟩
    unfold requestedMillis remaining at fits
    omega
  | confirm positive expired second receipt reached =>
    obtain ⟨sampledFirst, sampledSecond, _, observed, _, _⟩ := receipt.reads
    have secondSample : ∃ value, second.reply = .time value := by
      cases named : second.reply with
      | time value => exact ⟨value, rfl⟩
      | error errno positive bounded =>
        rw [named] at observed
        cases observed
    obtain ⟨value, valid⟩ := secondSample
    exact ⟨second, value, valid, reached, .inr rfl⟩
  | fallback positive expired second receipt ahead following nativeFollowing =>
    have valid := nativeFollowing.reply
    rw [poll_zero_is_timeout nativeFollowing reachedWait] at valid
    obtain ⟨_, impossible⟩ := valid
    cases impossible

end Discv5.ShellReceive.RISCV64.Linux
