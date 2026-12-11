import Proofs.Discv5ShellReceiveRISCV64LinuxPreamble

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link ClockCompletion)

theorem SavedFrame.afterClock {place : Placement} {owner before after : Machine} {rf : Registers}
    (saved : SavedFrame place owner before rf) (stack : sp before = wrapperStack owner)
    (same : ∀ a, ¬Discv5.ShellNow.LinuxRISCV64.Owned (clockPlacement place before)
      (sp before) a → after.mem[a.toNat]? = before.mem[a.toNat]?)
    {table : DescriptorTable} {socket : Socket} {deadline : UInt64}
    (entry : Entry place table socket deadline owner) :
    SavedFrame place owner after rf := by
  intro i
  have grant := frameStoreGrant entry (offset := 16 + 8 * i.val)
    (width := 8) (by simp) (by omega) (by have bound := i.isLt; omega)
  apply (saved i).transfer
  intro j hj
  apply same
  intro allocation
  obtain ⟨v, timespec, physical⟩ := allocation
  change (Discv5.ShellNow.LinuxRISCV64.timespec (sp before)).Contains v at timespec
  rw [stack] at timespec
  have writable := (grant _ _ rfl).2 j hj
  have other := writeStackInside timespec
  have distinct : (frame owner).base + BitVec.ofNat 64 (16 + 8 * i.val) + BitVec.ofNat 64 j ≠ v := by
    intro address
    have valid := entry.valid (frame owner) (by simp [writableRegions])
    have bounds : (frame owner).base.toNat + 240 ≤ 2^64 := valid
    have small := i.isLt
    rw [← address] at timespec
    have endBound := timespec.2
    change ((frame owner).base + BitVec.ofNat 64 (16 + 8 * i.val) + BitVec.ofNat 64 j).toNat <
      (Discv5.ShellNow.LinuxRISCV64.timespec (wrapperStack owner)).base.toNat + 16 at endBound
    rw [clockStackBase, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 16 + 8 * i.val + j < 2^64 by omega),
      Nat.mod_eq_of_lt (show (frame owner).base.toNat + (16 + 8 * i.val + j) < 2^64 by omega)] at endBound
    omega
  exact entry.scratchAliases _ _ writable other distinct physical.symm

structure Arguments (initial : Machine) (rf : Registers) : Prop where
  stack : rf .stack = wrapperStack initial
  context : rf .s1 = (context initial).base
  untilAddress : rf .s2 = (deadlineWord initial).base
  event : rf .s3 = (eventStorage initial).base

structure FirstClockResult (place : Placement) (initial : Machine) (original : Registers)
    (completion : ClockCompletion) (state : RunState) : Prop where
  reached : Reached place initial state (sitePC (pc initial) 12)
  arguments : Arguments initial state.registers
  saved : SavedFrame place initial state.machine original
  now : state.registers .a0 = Discv5.ShellNow.reference completion.reply
  effect : state.effects = [.clock completion]
  bound : state.trace.length ≤ 30

theorem firstClockReached {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} (entry : Entry place table socket deadline initial)
    (rf : Registers) (known : agrees initial rf) (completion : ClockCompletion) :
    ∃ state, FirstClockResult place initial rf completion state := by
  obtain ⟨before, call⟩ := preambleReached entry rf known
  have linkValid : clockLink initial before.machine := Or.inl call.returnPC
  obtain ⟨after, events, returned, done, value, stable, stack, memory, trace, effects⟩ :=
    completedClock entry call.reached call.stack linkValid completion
  have bound := (RISCV64.Linux.discv5_shell_now.equal.termination _ completion _
    (clockEntry entry call.reached call.stack linkValid))
  obtain ⟨_, canonical, _, limit, unique, _⟩ := bound
  have eq := (unique _ _ done).2
  have argumentStack : before.registers .stack = wrapperStack initial := by
    have knownSP := call.reached.regs .stack
    change before.machine.regs.get? .x2 = _ at knownSP
    simpa [sp, knownSP] using call.stack
  refine ⟨after, ?_, ⟨stack.trans argumentStack, ?_, ?_, ?_⟩,
    call.saved.afterClock call.stack memory entry, value, ?_, ?_⟩
  · rw [call.returnPC] at returned
    exact returned
  · exact (stable .s1 rfl).trans call.context
  · exact (stable .s2 rfl).trans call.deadline
  · exact (stable .s3 rfl).trans call.event
  · rw [effects, call.noEffects]
    rfl
  · rw [trace, List.length_append, List.length_map, call.traceLength, eq]
    omega

end Discv5.ShellReceive.RISCV64.Linux
