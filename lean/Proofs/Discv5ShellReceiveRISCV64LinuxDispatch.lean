import Proofs.Discv5ShellReceiveRISCV64LinuxPoll

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc)

set_option maxRecDepth 13000

structure PollExit (place : Placement) (initial : Machine) (original : Registers)
    (before : RunState) (call : PollCall) (reply : PollCompletion) (state : RunState) : Prop where
  reached : Reached place initial state (sitePC (pc initial) 36)
  arguments : Arguments initial state.registers
  saved : SavedFrame place initial state.machine original
  value : state.registers .a0 = rawPoll reply
  delay : state.registers .s5 = before.registers .s5
  traceBound : state.trace.length ≤ before.trace.length + 10
  effects : state.effects = before.effects ++ [.poll call reply]

theorem pollExit {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers}
    {before state : RunState} (entry : Entry place table socket deadline initial)
    (ready : PollReady place initial original socket before state)
    (timer : before.registers .a2 = timerPointer initial ∨ before.registers .a2 = 0)
    (reply : PollCompletion) :
    ∃ next, PollExit place initial original before (pollCall place state.machine) reply next := by
  obtain ⟨after, atPC, regs, memory, trace, effects⟩ :=
    pollStep entry ready.reached (ready.loan entry timer) ready.number reply
  refine ⟨after, atPC, ?_, ready.savedAfter entry timer reply memory, ?_, ?_, ?_, ?_⟩
  · rw [regs]
    exact argsOfUnchanged ready.arguments rfl rfl rfl rfl
  · rw [regs]
    rfl
  · rw [regs]
    exact ready.delay
  · rw [trace]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have bound := ready.traceBound
    omega
  · rw [effects, ready.effects]

structure PollBranch (place : Placement) (initial : Machine) (original : Registers)
    (before : RunState) (call : PollCall) (reply : PollCompletion) (slot : Slot) (state : RunState) : Prop where
  reached : Reached place initial state (sitePC (pc initial) slot)
  arguments : Arguments initial state.registers
  saved : SavedFrame place initial state.machine original
  value : state.registers .a0 = rawPoll reply
  delay : state.registers .s5 = before.registers .s5
  auxiliary : slot ≠ 80 → state.registers .s4 = 0
  traceBound : state.trace.length ≤ before.trace.length + 15
  effects : state.effects = before.effects ++ [.poll call reply]

private theorem rawPollErrno {socket : Socket} {interval : Interval} {reply : PollCompletion}
    (valid : PollReceipt ⟨socket, interval⟩ reply) :
    ∀ e, reply.reply = .failed e → 18446744073709547521 ≤ (rawPoll reply).toNat := by
  intro e eq
  have fine := valid.reply
  change reply.reply.Valid .linux ⟨socket, interval⟩ at fine
  rw [eq] at fine
  have positive : 0 < e.toNat := fine.1
  have upper : e.toNat ≤ 4095 := fine.2
  unfold rawPoll
  rw [eq, BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : e.toNat < 2^64)]
  change 18446744073709547521 ≤ (2^64 - e.toNat) % 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

def pollBranchSlot (reply : PollReply) : Slot :=
  match reply with
  | .failed _ => 80
  | .signaled _ => 48
  | .timedOut => 41

theorem pollBranch {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers} {interval : Interval}
    {before state : RunState} {call : PollCall} {reply : PollCompletion} (entry : Entry place table socket deadline initial)
    (ready : PollExit place initial original before call reply state)
    (valid : PollReceipt ⟨socket, interval⟩ reply) :
    ∃ next, PollBranch place initial original before call reply (pollBranchSlot reply.reply) next := by
  let base := pc initial
  have edge36 : nextPC base 36 state.registers = sitePC base 37 := by
    change (base + 98#64) + 2#64 = base + 100#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s37, e37⟩ := continueAt entry 36 ready.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge36
  have edge37 : nextPC base 37 s37.registers = sitePC base 38 := by
    change (base + 100#64) + 2#64 = base + 102#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s38, e38⟩ := continueAt entry 37 e37.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge37
  have boundary : s38.registers .t6 = 18446744073709547521#64 := by
    rw [e38.registers, e37.registers]
    rfl
  have status : s38.registers .a0 = rawPoll reply := by
    rw [e38.registers, e37.registers]
    exact ready.value
  have args38 : Arguments initial s38.registers := by
    rw [e38.registers, e37.registers]
    exact argsOfUnchanged ready.arguments rfl rfl rfl rfl
  have saved38 := ready.saved.sameMemory (e38.memory.trans e37.memory)
  have delay38 : s38.registers .s5 = before.registers .s5 := by
    rw [e38.registers, e37.registers]
    exact ready.delay
  have effects38 : s38.effects = state.effects := e38.effects.trans e37.effects
  have bound38 : s38.trace.length ≤ before.trace.length + 12 := by
    rw [e38.trace, e37.trace]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have bound := ready.traceBound
    omega
  by_cases error : ∃ n, reply.reply = .failed n
  · obtain ⟨errno, failure⟩ := error
    have taken : nextPC base 38 s38.registers = sitePC base 80 := by
      change (if (s38.registers .t6).toNat ≤ (s38.registers .a0).toNat
        then base + 102#64 + 132#64 else base + 102#64 + 4#64) = base + 234#64
      rw [status, boundary, if_pos (show (18446744073709547521#64).toNat ≤ (rawPoll reply).toNat from
        rawPollErrno valid errno failure), BitVec.add_assoc]
      rfl
    obtain ⟨next, branch⟩ := continueAt entry 38 e38.reached
      (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) taken
    have slotEq : pollBranchSlot reply.reply = 80 := by rw [failure]; rfl
    refine ⟨next, ?_⟩
    rw [slotEq]
    refine ⟨branch.reached, ?_, saved38.sameMemory branch.memory, ?_, ?_, ?_, ?_, ?_⟩
    · rw [branch.registers]
      exact args38
    · exact (congrFun branch.registers .a0).trans status
    · exact (congrFun branch.registers .s5).trans delay38
    · intro impossible
      exact False.elim (impossible rfl)
    · rw [branch.trace]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [branch.effects, effects38]
      exact ready.effects
  · have skip : nextPC base 38 s38.registers = sitePC base 39 := by
      change (if (s38.registers .t6).toNat ≤ (s38.registers .a0).toNat
        then base + 102#64 + 132#64 else base + 102#64 + 4#64) = base + 106#64
      rw [status, boundary, if_neg ?_, BitVec.add_assoc]
      · rfl
      · cases replyCase : reply.reply with
        | timedOut => simp [rawPoll, replyCase]
        | signaled bits => simp [rawPoll, replyCase]
        | failed errno => exact False.elim (error ⟨errno, replyCase⟩)
    obtain ⟨s39, e39⟩ := continueAt entry 38 e38.reached
      (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) skip
    have edge39 : nextPC base 39 s39.registers = sitePC base 40 := by
      change (base + 106#64) + 2#64 = base + 108#64
      rw [BitVec.add_assoc]
      rfl
    obtain ⟨s40, e40⟩ := continueAt entry 39 e39.reached
      (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge39
    have status40 : s40.registers .a0 = rawPoll reply := by rw [e40.registers, e39.registers]; exact status
    have aux40 : s40.registers .s4 = 0 := by
      rw [e40.registers]
      change s39.registers .zero + 0#64 = 0#64
      rw [(Option.some.inj (e39.reached.regs .zero)).symm]
      rfl
    have edge40 : nextPC base 40 s40.registers = sitePC base (pollBranchSlot reply.reply) := by
      change (if ((s40.registers .a0 == s40.registers .zero) == false) = true
        then base + 108#64 + 24#64 else base + 108#64 + 2#64) = _
      rw [status40, (Option.some.inj (e40.reached.regs .zero)).symm, BitVec.add_assoc, BitVec.add_assoc]
      cases h : reply.reply with
      | timedOut => simp [rawPoll, h, pollBranchSlot]; rfl
      | signaled bits => simp [rawPoll, h, pollBranchSlot]; rfl
      | failed e => exact False.elim (error ⟨e, h⟩)
    obtain ⟨next, branch⟩ := continueAt entry 40 e40.reached
      (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge40
    refine ⟨next, branch.reached, ?_, saved38.sameMemory (branch.memory.trans (e40.memory.trans e39.memory)),
      ?_, ?_, fun _ => (congrFun branch.registers .s4).trans aux40, ?_, ?_⟩
    · rw [branch.registers, e40.registers, e39.registers]
      exact argsOfUnchanged args38 rfl rfl rfl rfl
    · exact (congrFun branch.registers .a0).trans status40
    · rw [branch.registers, e40.registers, e39.registers]
      exact delay38
    · rw [branch.trace, e40.trace, e39.trace]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [branch.effects, e40.effects, e39.effects, effects38]
      exact ready.effects

end Discv5.ShellReceive.RISCV64.Linux
