import Proofs.Discv5ShellReceiveRISCV64LinuxConfirm

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc ClockCompletion)

set_option maxRecDepth 13000

theorem finishPoll {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers}
    {before state : RunState} {call : PollCall} {reply : PollCompletion}
    (entry : Entry place table socket deadline initial)
    (branch : PollBranch place initial original before call reply (pollBranchSlot reply.reply) state)
    (guard : reply.reply = .timedOut → before.registers .s5 = 0)
    (bound : state.trace.length ≤ 103) :
    ∃ next, WaitReady place initial original (pollResult reply.reply) next ∧
      next.effects = state.effects := by
  cases h : reply.reply with
  | timedOut =>
    have target : PollBranch place initial original before call reply 41 state := by
      rw [h] at branch
      exact branch
    obtain ⟨next, decided⟩ := timeoutBranch entry target
    rw [if_pos (guard h)] at decided
    exact ⟨next, classifiedTimeout decided (by have b := decided.traceBound; omega), decided.effects⟩
  | signaled bits =>
    have target : PollBranch place initial original before call reply 48 state := by
      rw [h] at branch
      exact branch
    exact ⟨state, classifiedSignal target (by omega), rfl⟩
  | failed e =>
    have target : PollBranch place initial original before call reply 80 state := by
      rw [h] at branch
      exact branch
    exact classifiedError entry target h bound

private theorem delayPositive {deadline : UInt64} {first : ClockCompletion} (positive : 0 < requestedMillis deadline first) :
    BitVec.ofNat 64 (requestedMillis deadline first) ≠ 0 := by
  intro zero
  have n := congrArg BitVec.toNat zero
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (waitFits deadline first)] at n
  change requestedMillis deadline first = 0 at n
  omega

structure PollArguments (place : Placement) (initial : Machine) (socket : Socket)
    (trap : Machine) (duration : Option (Address × Address)) : Prop where
  number : (pollCall place trap).number = 73
  fds : (pollCall place trap).fds = pollPointer initial
  count : (pollCall place trap).count = 1
  mask : (pollCall place trap).signalMask = 0
  size : (pollCall place trap).signalSetSize = 8
  descriptor : (pollCall place trap).descriptor = socket.descriptor.toBitVec.setWidth 32
  events : (pollCall place trap).events = 1
  durationMatches : (pollCall place trap).duration = duration

def WaitEffects {socket : Socket} {deadline : UInt64} {first : ClockCompletion}
    {primary : PollCompletion} {outcome : WaitResult}
    (place : Placement) (initial trap : Machine) (state : RunState) :
    WaitPlan socket deadline first primary outcome → Prop
  | .terminal _ => state.effects = [.clock first, .poll (pollCall place trap) primary]
  | .confirm _ _ second _ _ =>
    state.effects = [.clock first, .poll (pollCall place trap) primary, .clock second]
  | .fallback _ _ second _ _ following _ => ∃ unarmed,
    PollArguments place initial socket unarmed none ∧
    state.effects = [.clock first, .poll (pollCall place trap) primary,
      .clock second, .poll (pollCall place unarmed) following]

structure WaitWitness (place : Placement) (initial : Machine) (original : Registers)
    (socket : Socket) (deadline : UInt64) (exchange : Exchange socket deadline) (state : RunState) : Prop where
  ready : WaitReady place initial original exchange.outcome state
  firstTrap : ∃ trap, PollArguments place initial socket trap
    (some (timerWords (requestedMillis deadline exchange.first))) ∧
    WaitEffects place initial trap state exchange.waits

theorem resolvePlan {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers} {first : ClockCompletion}
    {primary : PollCompletion} {outcome : WaitResult} {timed trap state : RunState}
    (entry : Entry place table socket deadline initial)
    (times : TimedPollReady place initial original deadline first timed)
    (branch : PollBranch place initial original timed (pollCall place trap.machine) primary
      (pollBranchSlot primary.reply) state)
    (waits : WaitPlan socket deadline first primary outcome) :
    ∃ next, WaitReady place initial original outcome next ∧ WaitEffects place initial trap.machine next waits := by
  have bound : state.trace.length ≤ 59 := by
    have b := branch.traceBound
    have t := times.traceBound
    omega
  have effects : state.effects = [.clock first, .poll (pollCall place trap.machine) primary] := by
    rw [branch.effects, times.effects]
    rfl
  have secondStart (positive : 0 < requestedMillis deadline first) (expired : primary.reply = .timedOut)
      (second : ClockCompletion) :
      ∃ next call, SecondClock place initial original call second next ∧
        next.trace.length ≤ 79 ∧ next.effects =
          [.clock first, .poll (pollCall place trap.machine) primary, .clock second] := by
    have target : PollBranch place initial original timed (pollCall place trap.machine) primary 41 state := by
      rw [expired] at branch
      exact branch
    obtain ⟨call, ready⟩ := timeoutBranch entry target
    have positiveWord : timed.registers .s5 ≠ 0 := by rw [times.delay]; exact delayPositive positive
    rw [if_neg positiveWord] at ready
    obtain ⟨next, sampled⟩ := confirmClockReached entry ready second
    refine ⟨next, call, sampled, ?_, ?_⟩
    · have b := ready.traceBound
      have c := sampled.traceBound
      omega
    · rw [sampled.effects, ready.effects, effects]
      rfl
  cases waits with
  | terminal done =>
    obtain ⟨next, ready, result⟩ := finishPoll entry branch (fun h => by rw [times.delay, done h]; rfl) (by omega)
    exact ⟨next, ready, result.trans effects⟩
  | confirm positive expired second receipt finished =>
    obtain ⟨next, call, sampled, sampleBound, sampleEffects⟩ := secondStart positive expired second
    obtain ⟨after, checked⟩ := confirmed entry sampled
    rw [decide_eq_true finished] at checked
    refine ⟨after, ⟨checked.reached, checked.arguments, checked.saved, checked.auxiliary, ?_⟩,
      checked.effects.trans sampleEffects⟩
    have b := checked.traceBound
    omega
  | fallback positive expired second receipt ahead following valid =>
    obtain ⟨next, call, sampled, sampleBound, sampleEffects⟩ := secondStart positive expired second
    obtain ⟨retry, checked⟩ := confirmed entry sampled
    have pending : ¬deadline.toNat ≤ (observedClock second.reply).encoded.toNat := by omega
    rw [decide_eq_false_iff_not.mpr pending] at checked
    have noTimer := checked.noTimer rfl
    obtain ⟨unarmed, poll⟩ := pollReady entry checked.reached checked.arguments checked.saved
    obtain ⟨completed, reply⟩ := pollExit entry poll (Or.inr noTimer) following
    obtain ⟨branched, path⟩ := pollBranch entry reply valid
    have branchBound : branched.trace.length ≤ 103 := by
      have b := path.traceBound
      have c := checked.traceBound
      omega
    obtain ⟨after, ready, effect⟩ := finishPoll entry path (fun _ => checked.zeroDelay rfl) branchBound
    refine ⟨after, ready, ⟨unarmed.machine,
      ⟨poll.number, poll.fds, poll.count, poll.mask, poll.size, poll.descriptor, poll.events, poll.noTimer noTimer⟩, ?_⟩⟩
    rw [effect, path.effects, checked.effects, sampleEffects]
    rfl

theorem waitWitness {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} (entry : Entry place table socket deadline initial)
    (original : Registers) (known : agrees initial original) (exchange : Exchange socket deadline) :
    ∃ next, WaitWitness place initial original socket deadline exchange next := by
  obtain ⟨sampled, clock⟩ := firstClockReached entry original known exchange.first
  obtain ⟨delay, ready⟩ := delayReady entry clock
  obtain ⟨timed, times⟩ := timedPollReady entry ready
  obtain ⟨trap, poll⟩ := pollReady entry times.reached times.arguments times.saved
  obtain ⟨completed, reply⟩ := pollExit entry poll (Or.inl times.pointer) exchange.primary
  obtain ⟨branched, path⟩ := pollBranch entry reply exchange.finite
  obtain ⟨after, status, effects⟩ := resolvePlan entry times path exchange.waits
  refine ⟨after, status, ⟨trap.machine, ?_, effects⟩⟩
  exact ⟨poll.number, poll.fds, poll.count, poll.mask, poll.size, poll.descriptor, poll.events,
    poll.timerWords entry times.pointer times.seconds times.nanoseconds⟩

end Discv5.ShellReceive.RISCV64.Linux
