import Proofs.Discv5ShellReceiveRISCV64LinuxWait

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc ClockCompletion)

set_option maxRecDepth 13000

structure Recheck (place : Placement) (initial : Machine) (original : Registers)
    (before : RunState) (finished : Bool) (state : RunState) : Prop where
  reached : Reached place initial state (sitePC (pc initial) (if finished then 81 else 26))
  arguments : Arguments initial state.registers
  saved : SavedFrame place initial state.machine original
  auxiliary : state.registers .s4 = 0
  zeroDelay : finished = false → state.registers .s5 = 0
  noTimer : finished = false → state.registers .a2 = 0
  traceBound : state.trace.length ≤ before.trace.length + 5
  effects : state.effects = before.effects

theorem confirmed {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {original : Registers}
    {second : ClockCompletion} {before state : RunState}
    (entry : Entry place table socket deadline initial)
    (read : SecondClock place initial original before second state) :
    ∃ next, Recheck place initial original state
      (decide (deadline.toNat ≤ (observedClock second.reply).encoded.toNat)) next := by
  let base := pc initial
  have load : LoadGranted initial ((operation 43).readAddress state.registers) := by
    change LoadGranted initial (some (state.registers .s2 + 0#64))
    rw [read.arguments.untilAddress, BitVec.add_zero]
    exact deadlineLoadGrant entry
  have edge43 : nextPC base 43 state.registers = sitePC base 44 := by
    change (base + 118#64) + 4#64 = base + 122#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨loaded, e44⟩ := continueAt entry 43 read.reached
    (by intro h; cases h) rfl load (noStore initial) True.intro (by intro h; cases h) edge43
  have deadlineValue : loaded.registers .t0 = deadline.toBitVec := by
    rw [e44.registers]
    change mappedBytes (memoryView place state.machine) (state.registers .s2 + 0#64) 8 = _
    rw [read.arguments.untilAddress, BitVec.add_zero]
    exact deadlineWordStable entry read.reached.frame
  have clockValue : loaded.registers .a0 = Discv5.ShellNow.reference second.reply :=
    (congrFun e44.registers .a0).trans read.sample
  have aux : loaded.registers .s4 = 0 := (congrFun e44.registers .s4).trans read.auxiliary
  have args : Arguments initial loaded.registers := by
    rw [e44.registers]
    exact argsAfterLoadTemp read.arguments _
  have comparison : (loaded.registers .t0).toNat ≤ (loaded.registers .a0).toNat ↔
      deadline.toNat ≤ (observedClock second.reply).encoded.toNat := by
    rw [deadlineValue, clockValue, clockAt]
    rfl
  by_cases finished : deadline.toNat ≤ (observedClock second.reply).encoded.toNat
  · have edge : nextPC base 44 loaded.registers = sitePC base 81 := by
      change (if (loaded.registers .t0).toNat ≤ (loaded.registers .a0).toNat
        then base + 122#64 + 116#64 else base + 122#64 + 4#64) = base + 238#64
      rw [if_pos (comparison.mpr finished), BitVec.add_assoc]
      rfl
    obtain ⟨next, ran⟩ := continueAt entry 44 e44.reached
      (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge
    rw [decide_eq_true finished]
    refine ⟨next, ran.reached, ?_, read.saved.sameMemory (ran.memory.trans e44.memory),
      (congrFun ran.registers .s4).trans aux, (by intro h; cases h), (by intro h; cases h), ?_, ran.effects.trans e44.effects⟩
    · rw [ran.registers]
      exact args
    · rw [ran.trace, e44.trace]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  · have edge44 : nextPC base 44 loaded.registers = sitePC base 45 := by
      change (if (loaded.registers .t0).toNat ≤ (loaded.registers .a0).toNat
        then base + 122#64 + 116#64 else base + 122#64 + 4#64) = base + 126#64
      rw [if_neg (fun same => finished (comparison.mp same)), BitVec.add_assoc]
      rfl
    obtain ⟨s45, e45⟩ := continueAt entry 44 e44.reached
      (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge44
    have edge45 : nextPC base 45 s45.registers = sitePC base 46 := by
      change (base + 126#64) + 2#64 = base + 128#64
      rw [BitVec.add_assoc]
      rfl
    obtain ⟨s46, e46⟩ := continueAt entry 45 e45.reached
      (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge45
    have edge46 : nextPC base 46 s46.registers = sitePC base 47 := by
      change (base + 128#64) + 2#64 = base + 130#64
      rw [BitVec.add_assoc]
      rfl
    obtain ⟨s47, e47⟩ := continueAt entry 46 e46.reached
      (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge46
    have edge47 : nextPC base 47 s47.registers = sitePC base 26 := by
      change (base + 130#64) + (-58#64) = base + 72#64
      rw [BitVec.add_assoc]
      rfl
    obtain ⟨next, loop⟩ := continueAt entry 47 e47.reached
      (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge47
    rw [decide_eq_false_iff_not.mpr finished]
    refine ⟨next, loop.reached, ?_,
      read.saved.sameMemory (loop.memory.trans (e47.memory.trans (e46.memory.trans (e45.memory.trans e44.memory)))),
      ?_, ?_, ?_, ?_, loop.effects.trans (e47.effects.trans (e46.effects.trans (e45.effects.trans e44.effects)))⟩
    · rw [loop.registers, e47.registers, e46.registers, e45.registers]
      exact argsOfUnchanged args rfl rfl rfl rfl
    · rw [loop.registers, e47.registers, e46.registers, e45.registers]
      exact aux
    · intro _
      rw [loop.registers, e47.registers, e46.registers]
      change s45.registers .zero + 0#64 = 0#64
      rw [(Option.some.inj (e45.reached.regs .zero)).symm]
      rfl
    · intro _
      rw [loop.registers, e47.registers]
      change s46.registers .zero + 0#64 = 0#64
      rw [(Option.some.inj (e46.reached.regs .zero)).symm]
      rfl
    · rw [loop.trace, e47.trace, e46.trace, e45.trace, e44.trace]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

end Discv5.ShellReceive.RISCV64.Linux
