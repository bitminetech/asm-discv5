import Proofs.Discv5ShellReceiveRISCV64LinuxTraceSafe
import Proofs.Discv5ShellReceiveRISCV64LinuxWaitPlan

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc ClockCompletion)

theorem finiteBoundary {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} (entry : Entry place table socket deadline initial)
    (original : Registers) (known : agrees initial original) (first : ClockCompletion) :
    ∃ timed trap, TimedPollReady place initial original deadline first timed ∧
      PollReady place initial original socket timed trap ∧
      PollArguments place initial socket trap.machine (some (timerWords (requestedMillis deadline first))) := by
  obtain ⟨sampled, clock⟩ := firstClockReached entry original known first
  obtain ⟨delay, ready⟩ := delayReady entry clock
  obtain ⟨timed, times⟩ := timedPollReady entry ready
  obtain ⟨trap, poll⟩ := pollReady entry times.reached times.arguments times.saved
  exact ⟨timed, trap, times, poll, ⟨poll.number, poll.fds, poll.count, poll.mask, poll.size, poll.descriptor,
    poll.events, poll.timerWords entry times.pointer times.seconds times.nanoseconds⟩⟩

def PendingBehavior : Prop :=
  (∀ place table socket deadline initial original first,
    Entry place table socket deadline initial → agrees initial original →
    ∃ trap trace, Replay place initial initial trace [.clock first] trap ∧
      trap.regs.get? .PC = some (sitePC (pc initial) 35) ∧
      PollArguments place initial socket trap (some (timerWords (requestedMillis deadline first))) ∧
      TraceWithin place initial trace ∧ trace.length ≤ 53) ∧
  (∀ place table socket deadline initial original first primary second,
    Entry place table socket deadline initial → agrees initial original →
    PollReceipt ⟨socket, .finite (requestedMillis deadline first)⟩ primary →
    0 < requestedMillis deadline first → primary.reply = .timedOut →
    ∀ receipt : ConfirmReceipt deadline first second,
    (observedClock second.reply).encoded.toNat < deadline.toNat →
    ∃ finite unarmed trace,
      Replay place initial initial trace [.clock first, .poll (pollCall place finite) primary, .clock second] unarmed ∧
      unarmed.regs.get? .PC = some (sitePC (pc initial) 35) ∧
      PollArguments place initial socket finite (some (timerWords (requestedMillis deadline first))) ∧
      PollArguments place initial socket unarmed none ∧ (pollCall place unarmed).timeout = 0 ∧
      TraceWithin place initial trace ∧ trace.length ≤ 93 ∧
      LinuxWait.Saturated receipt.samples.waitEntryHostNs
        (LinuxWait.relativeNs deadline (observedClock first.reply)))

theorem pendingBehavior : PendingBehavior := by
  constructor
  · intro place table socket deadline initial original first entry known
    obtain ⟨timed, trap, times, poll, arguments⟩ := finiteBoundary entry original known first
    have transcript := poll.effects.trans times.effects
    have replay := transcript ▸ poll.reached.replay
    exact ⟨trap.machine, trap.trace, replay, poll.reached.address, arguments, replay.traceSafe entry,
      by have a := poll.traceBound; have b := times.traceBound; omega⟩
  · intro place table socket deadline initial original first primary second entry known finite positive expired receipt ahead
    obtain ⟨timed, trap, times, poll, arguments⟩ := finiteBoundary entry original known first
    obtain ⟨completed, reply⟩ := pollExit entry poll (Or.inl times.pointer) primary
    obtain ⟨branched, path⟩ := pollBranch entry reply finite
    rw [expired] at path
    obtain ⟨call, ready⟩ := timeoutBranch entry path
    have delay : timed.registers .s5 ≠ 0 := by
      rw [times.delay]
      intro zero
      have n := congrArg BitVec.toNat zero
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (waitFits deadline first)] at n
      change requestedMillis deadline first = 0 at n
      omega
    rw [if_neg delay] at ready
    obtain ⟨sampled, secondClock⟩ := confirmClockReached entry ready second
    obtain ⟨retry, checked⟩ := confirmed entry secondClock
    have early : ¬deadline.toNat ≤ (observedClock second.reply).encoded.toNat := by omega
    rw [decide_eq_false_iff_not.mpr early] at checked
    have zero := checked.noTimer rfl
    obtain ⟨unarmed, wait⟩ := pollReady entry checked.reached checked.arguments checked.saved
    have effects : unarmed.effects = [.clock first, .poll (pollCall place trap.machine) primary, .clock second] := by
      rw [wait.effects, checked.effects, secondClock.effects, ready.effects, path.effects, times.effects]
      rfl
    have replay := effects ▸ wait.reached.replay
    refine ⟨trap.machine, unarmed.machine, unarmed.trace, replay, wait.reached.address, arguments,
      ⟨wait.number, wait.fds, wait.count, wait.mask, wait.size, wait.descriptor, wait.events, wait.noTimer zero⟩,
      ?_, replay.traceSafe entry, ?_, ?_⟩
    · exact wait.timeout.trans zero
    · have a := wait.traceBound
      have b := checked.traceBound
      have c := secondClock.traceBound
      have d := ready.traceBound
      have e := path.traceBound
      have f := times.traceBound
      omega
    · have initialAhead : (observedClock first.reply).encoded.toNat < deadline.toNat := by
        unfold requestedMillis remaining at positive
        omega
      exact LinuxWait.early_expiry_is_saturated receipt.reads initialAhead receipt.elapsed ahead

end Discv5.ShellReceive.RISCV64.Linux
