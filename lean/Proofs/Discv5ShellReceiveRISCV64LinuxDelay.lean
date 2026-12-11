import Proofs.Discv5ShellReceiveRISCV64LinuxValues

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc ClockCompletion)

set_option maxRecDepth 13000

theorem argsOfUnchanged {owner : Machine} {before after : Registers}
    (original : Arguments owner before)
    (stack : after .stack = before .stack) (ctx : after .s1 = before .s1)
    (deadline : after .s2 = before .s2) (event : after .s3 = before .s3) :
    Arguments owner after :=
  ⟨stack.trans original.stack, ctx.trans original.context, deadline.trans original.untilAddress,
    event.trans original.event⟩

theorem argsAfterLoadTemp {owner : Machine} {before : Registers} (args : Arguments owner before)
    (value : Address) : Arguments owner (update before .t0 value) :=
  argsOfUnchanged args rfl rfl rfl rfl

theorem subtractDelay {deadline : UInt64} {first : ClockCompletion}
    (waiting : (observedClock first.reply).encoded.toNat < deadline.toNat) :
    deadline.toBitVec - Discv5.ShellNow.reference first.reply =
      BitVec.ofNat 64 (requestedMillis deadline first) := by
  rw [nonnegativeDelay, if_neg (by omega : ¬deadline.toNat ≤ (observedClock first.reply).encoded.toNat)]

theorem clockAt {first : ClockCompletion} :
    (Discv5.ShellNow.reference first.reply).toNat = (observedClock first.reply).encoded.toNat :=
  congrArg BitVec.toNat (observed_clock_word first.reply).symm

structure DelayReady (place : Placement) (initial : Machine) (original : Registers)
    (deadline : UInt64) (first : ClockCompletion) (state : RunState) : Prop where
  reached : Reached place initial state (sitePC (pc initial) 16)
  arguments : Arguments initial state.registers
  remaining : state.registers .t1 = BitVec.ofNat 64 (requestedMillis deadline first)
  saved : SavedFrame place initial state.machine original
  traceBound : state.trace.length ≤ 34
  effects : state.effects = [.clock first]

theorem delayReady {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers} {clock : ClockCompletion}
    {state : RunState} (entry : Entry place table socket deadline initial)
    (sampled : FirstClockResult place initial original clock state) :
    ∃ next, DelayReady place initial original deadline clock next := by
  let base := pc initial
  have load : LoadGranted initial ((operation 12).readAddress state.registers) := by
    change LoadGranted initial (some (state.registers .s2 + 0#64))
    rw [sampled.arguments.untilAddress, BitVec.add_zero]
    exact deadlineLoadGrant entry
  have edge : nextPC base 12 state.registers = sitePC base 13 := by
    change (base + 26#64) + 4#64 = base + 30#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨loaded, read⟩ := continueAt entry 12 sampled.reached
    (by intro h; cases h) rfl load (noStore initial) True.intro (by intro h; cases h) edge
  have hWord : loaded.registers .t0 = deadline.toBitVec := by
    rw [read.registers]
    change mappedBytes (memoryView place state.machine) (state.registers .s2 + 0#64) 8 = _
    rw [sampled.arguments.untilAddress, BitVec.add_zero]
    exact deadlineWordStable entry sampled.reached.frame
  have args1 : Arguments initial loaded.registers := by
    rw [read.registers]
    exact argsAfterLoadTemp sampled.arguments _
  have edge : nextPC base 13 loaded.registers = sitePC base 14 := by
    change (base + 30#64) + 4#64 = base + 34#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨diff, subtract⟩ := continueAt entry 13 read.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge
  have hDeadline : diff.registers .t0 = deadline.toBitVec :=
    (congrFun subtract.registers .t0).trans hWord
  have hClock : diff.registers .a0 = Discv5.ShellNow.reference clock.reply :=
    (congrFun subtract.registers .a0).trans ((congrFun read.registers .a0).trans sampled.now)
  have hDiff : diff.registers .t1 = deadline.toBitVec - Discv5.ShellNow.reference clock.reply := by
    rw [subtract.registers]
    change loaded.registers .t0 - loaded.registers .a0 = _
    rw [hWord, ← hClock, subtract.registers]
    rfl
  have args2 : Arguments initial diff.registers := by
    rw [subtract.registers]
    exact argsOfUnchanged args1 rfl rfl rfl rfl
  have save2 : SavedFrame place initial diff.machine original := fun i =>
    (sampled.saved i).sameMemory (subtract.memory.trans read.memory)
  have bound2 : diff.trace.length ≤ 32 := by
    rw [subtract.trace, read.trace]
    simpa only [List.length_append, List.length_cons, List.length_nil] using Nat.add_le_add_right sampled.bound 2
  have effects2 : diff.effects = [.clock clock] :=
    subtract.effects.trans (read.effects.trans sampled.effect)
  have deadlineNat : (diff.registers .t0).toNat = deadline.toNat := by rw [hDeadline]; rfl
  have sampleNat : (diff.registers .a0).toNat = (observedClock clock.reply).encoded.toNat := (congrArg BitVec.toNat hClock).trans clockAt
  by_cases pending : (observedClock clock.reply).encoded.toNat < deadline.toNat
  · have taken : nextPC base 14 diff.registers = sitePC base 16 := by
      change (if (diff.registers .a0).toNat < (diff.registers .t0).toNat
        then base + 34#64 + 6#64 else base + 34#64 + 4#64) = base + 40#64
      rw [deadlineNat, sampleNat, if_pos pending, BitVec.add_assoc]
      rfl
    obtain ⟨next, branch⟩ := continueAt entry 14 subtract.reached
      (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) taken
    refine ⟨next, branch.reached, ?_, ?_, (fun i => (save2 i).sameMemory branch.memory), ?_,
      branch.effects.trans effects2⟩
    · rw [branch.registers]; exact argsOfUnchanged args2 rfl rfl rfl rfl
    · exact (congrFun branch.registers .t1).trans (hDiff.trans (subtractDelay pending))
    · rw [branch.trace, List.length_append]; simp; omega
  · have skip : nextPC base 14 diff.registers = sitePC base 15 := by
      change (if (diff.registers .a0).toNat < (diff.registers .t0).toNat
        then base + 34#64 + 6#64 else base + 34#64 + 4#64) = base + 38#64
      rw [deadlineNat, sampleNat, if_neg pending, BitVec.add_assoc]
      rfl
    obtain ⟨branch, taken⟩ := continueAt entry 14 subtract.reached
      (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) skip
    have edge : nextPC base 15 branch.registers = sitePC base 16 := by
      change (base + 38#64) + 2#64 = base + 40#64
      rw [BitVec.add_assoc]
      rfl
    obtain ⟨next, cleared⟩ := continueAt entry 15 taken.reached
      (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge
    refine ⟨next, cleared.reached, ?_, ?_, (fun i => (save2 i).sameMemory (cleared.memory.trans taken.memory)), ?_,
      cleared.effects.trans (taken.effects.trans effects2)⟩
    · rw [cleared.registers, taken.registers]; exact argsOfUnchanged args2 rfl rfl rfl rfl
    · have zero : branch.registers .zero = 0#64 := (Option.some.inj (taken.reached.regs .zero)).symm
      rw [cleared.registers]
      change branch.registers .zero + 0#64 = _
      rw [zero, BitVec.add_zero, nonnegativeDelay, if_pos (by omega)]
    · rw [cleared.trace, taken.trace]; simp only [List.length_append, List.length_cons, List.length_nil]; omega

end Discv5.ShellReceive.RISCV64.Linux
