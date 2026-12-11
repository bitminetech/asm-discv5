import Proofs.Discv5ShellReceiveRISCV64LinuxDispatch

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link ClockCompletion)

set_option maxRecDepth 13000

def waitSite : WaitResult → Slot
  | .idle _ => 81
  | .ready => 48

structure WaitReady (place : Placement) (initial : Machine) (original : Registers)
    (outcome : WaitResult) (state : RunState) : Prop where
  reached : Reached place initial state (sitePC (pc initial) (waitSite outcome))
  arguments : Arguments initial state.registers
  saved : SavedFrame place initial state.machine original
  status : match outcome with
    | .ready => True
    | .idle errno => state.registers .s4 = errno.toBitVec
  traceBound : state.trace.length ≤ 104

theorem classifiedError {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers} {before state : RunState}
    {call : PollCall} {reply : PollCompletion} {errno : UInt32}
    (entry : Entry place table socket deadline initial)
    (branch : PollBranch place initial original before call reply 80 state)
    (failure : reply.reply = .failed errno) (bound : state.trace.length ≤ 103) :
    ∃ next, WaitReady place initial original (.idle (UInt64.ofNat errno.toNat)) next ∧
      next.effects = state.effects := by
  let base := pc initial
  have edge : nextPC base 80 state.registers = sitePC base 81 := by
    change (base + 234#64) + 4#64 = base + 238#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨next, ran⟩ := continueAt entry 80 branch.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge
  refine ⟨next, ⟨ran.reached, ?_, branch.saved.sameMemory ran.memory, ?_, ?_⟩, ran.effects⟩
  · rw [ran.registers]
    exact argsOfUnchanged branch.arguments rfl rfl rfl rfl
  · rw [ran.registers]
    change state.registers .zero - state.registers .a0 = _
    rw [(Option.some.inj (branch.reached.regs .zero)).symm, branch.value, rawPoll, failure]
    change 0#64 - (-BitVec.ofNat 64 errno.toNat) = BitVec.ofNat 64 errno.toNat
    simp
  · rw [ran.trace]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem classifiedSignal {place : Placement} {initial : Machine} {original : Registers}
    {before state : RunState} {call : PollCall} {reply : PollCompletion}
    (branch : PollBranch place initial original before call reply 48 state) (bound : state.trace.length ≤ 104) :
    WaitReady place initial original .ready state :=
  ⟨branch.reached, branch.arguments, branch.saved, True.intro, bound⟩

structure ZeroDispatch (place : Placement) (initial : Machine) (original : Registers)
    (before : RunState) (slot : Slot) (state : RunState) : Prop where
  reached : Reached place initial state (sitePC (pc initial) slot)
  arguments : Arguments initial state.registers
  saved : SavedFrame place initial state.machine original
  auxiliary : state.registers .s4 = 0
  traceBound : state.trace.length ≤ before.trace.length + 1
  effects : state.effects = before.effects

theorem timeoutBranch {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers}
    {before state : RunState} {call : PollCall} {reply : PollCompletion}
    (entry : Entry place table socket deadline initial)
    (branch : PollBranch place initial original before call reply 41 state) :
    ∃ next, ZeroDispatch place initial original state (if before.registers .s5 = 0 then 81 else 42) next := by
  let base := pc initial
  have edge : nextPC base 41 state.registers =
      sitePC base (if before.registers .s5 = 0 then 81 else 42) := by
    change (if ((state.registers .s5 == state.registers .zero) == true) = true
      then base + 110#64 + 128#64 else base + 110#64 + 4#64) = _
    rw [branch.delay, (Option.some.inj (branch.reached.regs .zero)).symm]
    by_cases h : before.registers .s5 = 0
    · rw [if_pos h, h]
      change (base + 110#64) + 128#64 = base + 238#64
      rw [BitVec.add_assoc]
      rfl
    · have different : (before.registers .s5 == 0#64) = false := beq_eq_false_iff_ne.mpr h
      rw [if_neg h, different]
      change (base + 110#64) + 4#64 = base + 114#64
      rw [BitVec.add_assoc]
      rfl
  obtain ⟨after, ran⟩ := continueAt entry 41 branch.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge
  refine ⟨after, ran.reached, ?_, branch.saved.sameMemory ran.memory,
    (congrFun ran.registers .s4).trans (branch.auxiliary (by decide)), ?_, ran.effects⟩
  · rw [ran.registers]
    exact branch.arguments
  · rw [ran.trace]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem classifiedTimeout {place : Placement} {initial : Machine} {original : Registers}
    {before state : RunState}
    (branch : ZeroDispatch place initial original before 81 state) (bound : state.trace.length ≤ 104) :
    WaitReady place initial original (.idle 0) state :=
  ⟨branch.reached, branch.arguments, branch.saved, branch.auxiliary, bound⟩

structure SecondClock (place : Placement) (initial : Machine) (original : Registers)
    (before : RunState) (second : ClockCompletion) (state : RunState) : Prop where
  reached : Reached place initial state (sitePC (pc initial) 43)
  arguments : Arguments initial state.registers
  saved : SavedFrame place initial state.machine original
  auxiliary : state.registers .s4 = 0
  sample : state.registers .a0 = Discv5.ShellNow.reference second.reply
  traceBound : state.trace.length ≤ before.trace.length + 19
  effects : state.effects = before.effects ++ [.clock second]

theorem confirmClockReached {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers}
    {before state : RunState} (entry : Entry place table socket deadline initial)
    (start : ZeroDispatch place initial original before 42 state) (completion : ClockCompletion) :
    ∃ after, SecondClock place initial original state completion after := by
  let base := pc initial
  have edge : nextPC base 42 state.registers = clockBase base := by
    change (base + 114#64) + (-690#64) = base - 576#64
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  obtain ⟨call, linked⟩ := continueAt entry 42 start.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge
  have callStack : call.registers .stack = wrapperStack initial :=
    (congrFun linked.registers .stack).trans start.arguments.stack
  have stack : sp call.machine = wrapperStack initial := by
    have known := linked.reached.regs .stack
    change call.machine.regs.get? .x2 = _ at known
    simp [sp, known, callStack]
  have returnAddr : link call.machine = sitePC base 43 := by
    have known := linked.reached.regs .ra
    change call.machine.regs.get? .x1 = _ at known
    rw [link, known, Option.getD_some, linked.registers]
    change (base + 114#64) + 4#64 = base + 118#64
    rw [BitVec.add_assoc]
    rfl
  have linkValid : clockLink initial call.machine := Or.inr returnAddr
  obtain ⟨after, events, returned, done, value, stable, stack', memory, trace, effects⟩ :=
    completedClock entry linked.reached stack linkValid completion
  obtain ⟨_, canonical, _, limit, unique, _⟩ :=
    RISCV64.Linux.discv5_shell_now.equal.termination _ completion _
      (clockEntry entry linked.reached stack linkValid)
  have eq := (unique _ _ done).2
  refine ⟨after, ?_, ⟨stack'.trans callStack, ?_, ?_, ?_⟩,
    (start.saved.sameMemory linked.memory).afterClock stack memory entry, ?_, value, ?_, ?_⟩
  · rw [returnAddr] at returned
    exact returned
  · exact (stable .s1 rfl).trans ((congrFun linked.registers .s1).trans start.arguments.context)
  · exact (stable .s2 rfl).trans ((congrFun linked.registers .s2).trans start.arguments.untilAddress)
  · exact (stable .s3 rfl).trans ((congrFun linked.registers .s3).trans start.arguments.event)
  · exact (stable .s4 rfl).trans ((congrFun linked.registers .s4).trans start.auxiliary)
  · rw [trace, linked.trace, List.length_append, List.length_map, eq]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · rw [effects, linked.effects]

end Discv5.ShellReceive.RISCV64.Linux
