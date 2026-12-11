import Proofs.Discv5ShellSendRISCV64LinuxRoute

namespace Discv5.ShellSend.RISCV64.Linux

set_option linter.unusedSimpArgs false

open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

structure Restored (place : Placement) (completion : Completion) (initial : Machine) (action : Action)
    (rf : Registers) (before after : RunState) : Prop where
  reached : Reached place completion initial action after (link initial)
  stack : after.registers .stack = rf .stack
  callee : ∀ i : Fin 7, after.registers (savedRegister i) = rf (savedRegister i)
  value : after.registers .a0 = 0#64
  memory : after.machine.mem = before.machine.mem
  trace : after.trace = before.trace ++ nativePlan initial [40,41,42,43,44,45,46,47,48,49]
  count : after.trace.length = before.trace.length + 10
  effects : after.effects = before.effects

theorem restoreCaller {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} {completion : Completion}
    {rf : Registers} {before : RunState} (entry : Entry place table socket action initial)
    (known : agrees initial rf)
    (reach : Reached place completion initial action before (sitePC (pc initial) 40))
    (stack : before.registers .stack = (frame initial).base)
    (saved : SavedFrame place initial before.machine rf) :
    ∃ after, Restored place completion initial action rf before after := by
  let base := pc initial
  let s40 := before
  have stack40 : s40.registers .stack = (frame initial).base := stack
  have memory40 : s40.machine.mem = before.machine.mem := rfl
  have edge40 : nextPC base 40 s40.registers = sitePC base 41 := by
    change base + 110#64 + 2#64 = base + 112#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s41, e41⟩ := continueAt entry 40 reach (by decide) rfl (fun _ h => by cases h)
    (fun _ h => by cases h) (fun h => (by decide : (40 : Slot) ≠ 49) h |>.elim) edge40
  have stack41 : s41.registers .stack = (frame initial).base := by
    rw [e41.registers]
    exact stack40
  have memory41 : s41.machine.mem = before.machine.mem :=
    e41.memory.trans memory40
  have grant41 : LoadGranted initial action ((operation 41).readAddress s41.registers) := by
    change LoadGranted initial action (some (s41.registers .stack + 0#64))
    rw [stack41]
    exact frameLoadGrant entry (offset := 0) (by decide) (by decide)
  have word41 : WordAt place s41.machine ((frame initial).base + 0#64) (rf .ra) :=
    (saved 0).sameMemory memory41
  have edge41 : nextPC base 41 s41.registers = sitePC base 42 := by
    change base + 112#64 + 2#64 = base + 114#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s42, e42⟩ := continueAt entry 41 e41.reached (by decide) rfl grant41
    (fun _ h => by cases h) (fun h => (by decide : (41 : Slot) ≠ 49) h |>.elim) edge41
  have stack42 : s42.registers .stack = (frame initial).base := by
    rw [e42.registers]
    exact stack41
  have memory42 : s42.machine.mem = before.machine.mem :=
    e42.memory.trans memory41
  have grant42 : LoadGranted initial action ((operation 42).readAddress s42.registers) := by
    change LoadGranted initial action (some (s42.registers .stack + 8#64))
    rw [stack42]
    exact frameLoadGrant entry (offset := 8) (by decide) (by decide)
  have word42 : WordAt place s42.machine ((frame initial).base + 8#64) (rf .s1) :=
    (saved 1).sameMemory memory42
  have edge42 : nextPC base 42 s42.registers = sitePC base 43 := by
    change base + 114#64 + 2#64 = base + 116#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s43, e43⟩ := continueAt entry 42 e42.reached (by decide) rfl grant42
    (fun _ h => by cases h) (fun h => (by decide : (42 : Slot) ≠ 49) h |>.elim) edge42
  have stack43 : s43.registers .stack = (frame initial).base := by
    rw [e43.registers]
    exact stack42
  have memory43 : s43.machine.mem = before.machine.mem :=
    e43.memory.trans memory42
  have grant43 : LoadGranted initial action ((operation 43).readAddress s43.registers) := by
    change LoadGranted initial action (some (s43.registers .stack + 16#64))
    rw [stack43]
    exact frameLoadGrant entry (offset := 16) (by decide) (by decide)
  have word43 : WordAt place s43.machine ((frame initial).base + 16#64) (rf .s2) :=
    (saved 2).sameMemory memory43
  have edge43 : nextPC base 43 s43.registers = sitePC base 44 := by
    change base + 116#64 + 2#64 = base + 118#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s44, e44⟩ := continueAt entry 43 e43.reached (by decide) rfl grant43
    (fun _ h => by cases h) (fun h => (by decide : (43 : Slot) ≠ 49) h |>.elim) edge43
  have stack44 : s44.registers .stack = (frame initial).base := by
    rw [e44.registers]
    exact stack43
  have memory44 : s44.machine.mem = before.machine.mem :=
    e44.memory.trans memory43
  have grant44 : LoadGranted initial action ((operation 44).readAddress s44.registers) := by
    change LoadGranted initial action (some (s44.registers .stack + 24#64))
    rw [stack44]
    exact frameLoadGrant entry (offset := 24) (by decide) (by decide)
  have word44 : WordAt place s44.machine ((frame initial).base + 24#64) (rf .s3) :=
    (saved 3).sameMemory memory44
  have edge44 : nextPC base 44 s44.registers = sitePC base 45 := by
    change base + 118#64 + 2#64 = base + 120#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s45, e45⟩ := continueAt entry 44 e44.reached (by decide) rfl grant44
    (fun _ h => by cases h) (fun h => (by decide : (44 : Slot) ≠ 49) h |>.elim) edge44
  have stack45 : s45.registers .stack = (frame initial).base := by
    rw [e45.registers]
    exact stack44
  have memory45 : s45.machine.mem = before.machine.mem :=
    e45.memory.trans memory44
  have grant45 : LoadGranted initial action ((operation 45).readAddress s45.registers) := by
    change LoadGranted initial action (some (s45.registers .stack + 32#64))
    rw [stack45]
    exact frameLoadGrant entry (offset := 32) (by decide) (by decide)
  have word45 : WordAt place s45.machine ((frame initial).base + 32#64) (rf .s4) :=
    (saved 4).sameMemory memory45
  have edge45 : nextPC base 45 s45.registers = sitePC base 46 := by
    change base + 120#64 + 2#64 = base + 122#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s46, e46⟩ := continueAt entry 45 e45.reached (by decide) rfl grant45
    (fun _ h => by cases h) (fun h => (by decide : (45 : Slot) ≠ 49) h |>.elim) edge45
  have stack46 : s46.registers .stack = (frame initial).base := by
    rw [e46.registers]
    exact stack45
  have memory46 : s46.machine.mem = before.machine.mem :=
    e46.memory.trans memory45
  have grant46 : LoadGranted initial action ((operation 46).readAddress s46.registers) := by
    change LoadGranted initial action (some (s46.registers .stack + 40#64))
    rw [stack46]
    exact frameLoadGrant entry (offset := 40) (by decide) (by decide)
  have word46 : WordAt place s46.machine ((frame initial).base + 40#64) (rf .s5) :=
    (saved 5).sameMemory memory46
  have edge46 : nextPC base 46 s46.registers = sitePC base 47 := by
    change base + 122#64 + 2#64 = base + 124#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s47, e47⟩ := continueAt entry 46 e46.reached (by decide) rfl grant46
    (fun _ h => by cases h) (fun h => (by decide : (46 : Slot) ≠ 49) h |>.elim) edge46
  have stack47 : s47.registers .stack = (frame initial).base := by
    rw [e47.registers]
    exact stack46
  have memory47 : s47.machine.mem = before.machine.mem :=
    e47.memory.trans memory46
  have grant47 : LoadGranted initial action ((operation 47).readAddress s47.registers) := by
    change LoadGranted initial action (some (s47.registers .stack + 48#64))
    rw [stack47]
    exact frameLoadGrant entry (offset := 48) (by decide) (by decide)
  have word47 : WordAt place s47.machine ((frame initial).base + 48#64) (rf .s6) :=
    (saved 6).sameMemory memory47
  have edge47 : nextPC base 47 s47.registers = sitePC base 48 := by
    change base + 124#64 + 2#64 = base + 126#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s48, e48⟩ := continueAt entry 47 e47.reached (by decide) rfl grant47
    (fun _ h => by cases h) (fun h => (by decide : (47 : Slot) ≠ 49) h |>.elim) edge47
  have stack48 : s48.registers .stack = (frame initial).base := by
    rw [e48.registers]
    exact stack47
  have memory48 : s48.machine.mem = before.machine.mem :=
    e48.memory.trans memory47
  have edge48 : nextPC base 48 s48.registers = sitePC base 49 := by
    change base + 126#64 + 2#64 = base + 128#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s49, e49⟩ := continueAt entry 48 e48.reached (by decide) rfl (fun _ h => by cases h)
    (fun _ h => by cases h) (fun h => (by decide : (48 : Slot) ≠ 49) h |>.elim) edge48
  have memory49 : s49.machine.mem = before.machine.mem :=
    e49.memory.trans memory48
  have edge49 : nextPC base 49 s49.registers = link initial := by
    change s49.registers .ra = link initial
    rw [e49.registers, e48.registers, e47.registers, e46.registers, e45.registers,
      e44.registers, e43.registers, e42.registers]
    change mappedBytes (currentView place s41.machine) (s41.registers .stack + 0#64) 8 = link initial
    rw [stack41]
    have read : initial.regs.get? .x1 = some (rf .ra) := known .ra
    exact word41.trans (by simp only [link, read, Option.getD_some])
  obtain ⟨s50, e50⟩ := continueAt entry 49 e49.reached (by decide) rfl (fun _ h => by cases h)
    (fun _ h => by cases h) (fun _ => (show s49.registers .ra = link initial from edge49).symm ▸ entry.returnAligned) edge49
  have memory50 : s50.machine.mem = before.machine.mem :=
    e50.memory.trans memory49
  refine ⟨s50, e50.reached, ?_, ?_, ?_, memory50, ?_, ?_, ?_⟩
  · rw [e50.registers, e49.registers]
    change s48.registers .stack + 192#64 = rf .stack
    rw [stack48]
    have read : initial.regs.get? .x2 = some (rf .stack) := known .stack
    have old : sp initial = rf .stack := by simp only [sp, read, Option.getD_some]
    change sp initial - 192#64 + 192#64 = rf .stack
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    simpa using old
  · intro i
    have slots : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
        i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
    rcases i with ⟨i, fits⟩
    dsimp only at slots
    rcases slots with same | same | same | same | same | same | same <;> subst i
    · rw [e50.registers, e49.registers, e48.registers, e47.registers, e46.registers, e45.registers, e44.registers, e43.registers, e42.registers]
      change mappedBytes (currentView place s41.machine) (s41.registers .stack + 0#64) 8 =
        rf .ra
      rw [stack41]
      exact word41
    · rw [e50.registers, e49.registers, e48.registers, e47.registers, e46.registers, e45.registers, e44.registers, e43.registers]
      change mappedBytes (currentView place s42.machine) (s42.registers .stack + 8#64) 8 =
        rf .s1
      rw [stack42]
      exact word42
    · rw [e50.registers, e49.registers, e48.registers, e47.registers, e46.registers, e45.registers, e44.registers]
      change mappedBytes (currentView place s43.machine) (s43.registers .stack + 16#64) 8 =
        rf .s2
      rw [stack43]
      exact word43
    · rw [e50.registers, e49.registers, e48.registers, e47.registers, e46.registers, e45.registers]
      change mappedBytes (currentView place s44.machine) (s44.registers .stack + 24#64) 8 =
        rf .s3
      rw [stack44]
      exact word44
    · rw [e50.registers, e49.registers, e48.registers, e47.registers, e46.registers]
      change mappedBytes (currentView place s45.machine) (s45.registers .stack + 32#64) 8 =
        rf .s4
      rw [stack45]
      exact word45
    · rw [e50.registers, e49.registers, e48.registers, e47.registers]
      change mappedBytes (currentView place s46.machine) (s46.registers .stack + 40#64) 8 =
        rf .s5
      rw [stack46]
      exact word46
    · rw [e50.registers, e49.registers, e48.registers]
      change mappedBytes (currentView place s47.machine) (s47.registers .stack + 48#64) 8 =
        rf .s6
      rw [stack47]
      exact word47
  · rw [e50.registers, e49.registers, e48.registers, e47.registers, e46.registers,
      e45.registers, e44.registers, e43.registers, e42.registers, e41.registers]
    have zero : s40.registers .zero = 0#64 := (Option.some.inj (reach.regs .zero)).symm
    change s40.registers .zero + 0#64 = 0#64
    rw [zero]
    rfl
  · have trace41 := e41.plannedTrace reach (by decide) rfl rfl
    have trace42 := e42.plannedTrace e41.reached (by decide) (by change some (s41.registers .stack + 0#64) = some ((frame initial).base + 0#64); rw [stack41]) rfl
    have trace43 := e43.plannedTrace e42.reached (by decide) (by change some (s42.registers .stack + 8#64) = some ((frame initial).base + 8#64); rw [stack42]) rfl
    have trace44 := e44.plannedTrace e43.reached (by decide) (by change some (s43.registers .stack + 16#64) = some ((frame initial).base + 16#64); rw [stack43]) rfl
    have trace45 := e45.plannedTrace e44.reached (by decide) (by change some (s44.registers .stack + 24#64) = some ((frame initial).base + 24#64); rw [stack44]) rfl
    have trace46 := e46.plannedTrace e45.reached (by decide) (by change some (s45.registers .stack + 32#64) = some ((frame initial).base + 32#64); rw [stack45]) rfl
    have trace47 := e47.plannedTrace e46.reached (by decide) (by change some (s46.registers .stack + 40#64) = some ((frame initial).base + 40#64); rw [stack46]) rfl
    have trace48 := e48.plannedTrace e47.reached (by decide) (by change some (s47.registers .stack + 48#64) = some ((frame initial).base + 48#64); rw [stack47]) rfl
    have trace49 := e49.plannedTrace e48.reached (by decide) rfl rfl
    have trace50 := e50.plannedTrace e49.reached (by decide) rfl rfl
    rw [trace50, trace49, trace48, trace47, trace46, trace45, trace44, trace43, trace42, trace41]
    simp only [nativePlan, List.map_cons, List.map_nil, List.append_assoc, List.nil_append, List.cons_append, List.append_nil]
  · rw [e50.trace, e49.trace, e48.trace, e47.trace, e46.trace, e45.trace, e44.trace, e43.trace, e42.trace, e41.trace]
    simp
  · rw [e50.effects, e49.effects, e48.effects, e47.effects, e46.effects, e45.effects,
      e44.effects, e43.effects, e42.effects, e41.effects]

end Discv5.ShellSend.RISCV64.Linux
