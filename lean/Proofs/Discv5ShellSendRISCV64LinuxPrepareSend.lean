import Proofs.Discv5ShellSendRISCV64LinuxPacket

namespace Discv5.ShellSend.RISCV64.Linux

set_option linter.unusedSimpArgs false

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc)
open Discv5.ShellSockaddr (Layout sockaddr encoded)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem lengthBound (socket : Socket) (endpoint : Discv5.ShellSockaddr.UDPEndpoint) :
    (sockaddr .linux socket.family endpoint).length ≤ 32 := by
  cases endpoint <;> simp only [sockaddr] <;> split <;> simp [encoded] <;> split <;> simp

structure PacketBranch (place : Placement) (completion : Completion) (initial : Machine) (action : Action)
    (before after : RunState) (target : Slot) : Prop where
  reached : Reached place completion initial action after (sitePC (pc initial) target)
  value : after.registers .a0 = before.registers .a0
  error : after.registers .s4 = 97#64
  stack : after.registers .stack = before.registers .stack
  context : after.registers .s1 = before.registers .s1
  action : after.registers .s2 = before.registers .s2
  event : after.registers .s3 = before.registers .s3
  memory : after.machine.mem = before.machine.mem
  trace : after.trace = before.trace ++ nativePlan initial [24,25]
  count : after.trace.length = before.trace.length + 2
  effects : after.effects = before.effects

theorem branchPacket {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} {completion : Completion}
    {rf : Registers} {layout : Layout} {state : RunState} (entry : Entry place table socket action initial)
    (packet : PacketReady place completion initial action rf layout state) (bound : layout.length ≤ 32) :
    ∃ after, PacketBranch place completion initial action state after (if layout.length = 0 then 39 else 26) := by
  let base := pc initial
  have first : nextPC base 24 state.registers = sitePC base 25 := by
    change base + 62#64 + 4#64 = base + 66#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨middle, setError⟩ := continueAt entry 24 packet.reached (by decide) rfl
    (fun _ h => by cases h) (fun _ h => by cases h) (fun h => (by decide : (24 : Slot) ≠ 49) h |>.elim) first
  have length : middle.registers .a0 = BitVec.ofNat 64 layout.length := by
    rw [setError.registers]
    exact packet.length
  have zero : middle.registers .zero = 0#64 := (Option.some.inj (setError.reached.regs .zero)).symm
  have target : nextPC base 25 middle.registers =
      sitePC base (if layout.length = 0 then 39 else 26) := by
    change (if (middle.registers .a0 == middle.registers .zero) == true then base + 66#64 + 40#64
      else base + 66#64 + 2#64) = _
    rw [length, zero]
    by_cases unsupported : layout.length = 0
    · rw [if_pos unsupported, unsupported]
      change base + 66#64 + 40#64 = base + 106#64
      rw [BitVec.add_assoc]
      rfl
    · have notZero : BitVec.ofNat 64 layout.length ≠ 0#64 := by
        intro equal
        have n := congrArg BitVec.toNat equal
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show layout.length < 2^64 by omega)] at n
        exact unsupported n
      rw [if_neg unsupported, beq_eq_false_iff_ne.mpr notZero]
      change base + 66#64 + 2#64 = base + 68#64
      rw [BitVec.add_assoc]
      rfl
  obtain ⟨after, branch⟩ := continueAt entry 25 setError.reached (by decide) rfl
    (fun _ h => by cases h) (fun _ h => by cases h) (fun h => (by decide : (25 : Slot) ≠ 49) h |>.elim) target
  have regs : after.registers = middle.registers := branch.registers
  refine ⟨after, branch.reached, ?_, ?_, ?_, ?_, ?_, ?_,
    branch.memory.trans setError.memory, ?_, ?_, branch.effects.trans setError.effects⟩
  · rw [regs, setError.registers]
    rfl
  · rw [regs, setError.registers]
    have zeroBefore : state.registers .zero = 0#64 := (Option.some.inj (packet.reached.regs .zero)).symm
    change state.registers .zero + 97#64 = 97#64
    rw [zeroBefore]
    rfl
  · rw [regs, setError.registers]
    rfl
  · rw [regs, setError.registers]
    rfl
  · rw [regs, setError.registers]
    rfl
  · rw [regs, setError.registers]
    rfl
  · rw [branch.plannedTrace setError.reached (by decide) rfl rfl,
      setError.plannedTrace packet.reached (by decide) rfl rfl]
    simp only [nativePlan, List.map_cons, List.map_nil, List.append_assoc, List.nil_append, List.cons_append, List.append_nil]
  · rw [branch.trace, setError.trace]
    simp

theorem unsupportedEvent {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} {completion : Completion}
    {rf : Registers} {layout : Layout} {state : RunState} (entry : Entry place table socket action initial)
    (packet : PacketReady place completion initial action rf layout state) (unsupported : layout.length = 0) :
    ∃ after, EventReady place completion initial action rf after 97#64 ∧
      after.trace.length ≤ 60 ∧ after.effects = [] ∧
      after.trace = state.trace ++ nativePlan initial [24,25,39] := by
  obtain ⟨split, branch⟩ := branchPacket entry packet (by omega)
  rw [if_pos unsupported] at branch
  obtain ⟨after, ready, count, effects, seen⟩ := writeEventError entry branch.reached
    (branch.stack.trans packet.stack) (branch.event.trans packet.event) branch.error
    (fun i => (packet.frame i).sameMemory branch.memory)
    (packet.size.sameMemory branch.memory) (packet.kind.sameMemory branch.memory)
  refine ⟨after, ready, ?_, effects.trans (branch.effects.trans packet.effects), ?_⟩
  · rw [count, branch.count]
    have := packet.count
    omega
  · rw [seen, branch.trace]
    simp only [nativePlan, List.map_cons, List.map_nil, List.append_assoc, List.nil_append, List.cons_append, List.append_nil]

end Discv5.ShellSend.RISCV64.Linux
