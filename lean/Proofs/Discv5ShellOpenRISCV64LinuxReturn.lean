import Proofs.Discv5ShellOpenRISCV64LinuxSocket

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)

set_option maxRecDepth 13000

theorem SavedFrame.sameMemory {place : Placement} {s t u : Machine} {rf : Registers}
    (saved : SavedFrame place s t rf) (same : u.mem = t.mem) :
    SavedFrame place s u rf := fun i => (saved i).sameMemory same

structure Returned (ep : UDPEndpoint) (c : Exchange) (place : Placement) (initial : Machine) (original : Registers)
    (before state : RunState) : Prop where
  reached : Reached ep c place initial state (link initial)
  restored : ∀ i : Fin 7, state.registers (savedRegister i) = original (savedRegister i)
  stack : state.registers .stack = sp initial
  zero : state.registers .a0 = 0
  memory : state.machine.mem = before.machine.mem
  traceBound : state.trace.length ≤ before.trace.length + 10
  effects : state.effects = before.effects

theorem restore {c : Exchange} {place : Placement} {ep : UDPEndpoint} {initial : Machine} {original : Registers} {before : RunState}
    (entry : Entry place ep initial) (known : agrees initial original)
    (reached : Reached ep c place initial before (sitePC (pc initial) 87))
    (stack : before.registers .stack = localBase initial)
    (saved : SavedFrame place initial before.machine original) :
    ∃ next, Returned ep c place initial original before next := by
  let base := pc initial
  let s87 := before
  have r87 : Reached ep c place initial s87 (sitePC base 87) := reached
  have stack87 : s87.registers .stack = localBase initial := stack
  have saved87 : SavedFrame place initial s87.machine original := saved
  have edge87 : nextPC base 87 s87.registers = sitePC base 88 := by
    change (base + 254#64) + 2#64 = base + 256#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s88, e88⟩ := continueAt entry 87 r87
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge87
  have stack88 : s88.registers .stack = localBase initial :=
    (congrFun e88.registers .stack).trans stack87
  have saved88 := saved87.sameMemory e88.memory
  have edge88 : nextPC base 88 s88.registers = sitePC base 89 := by
    change (base + 256#64) + 2#64 = base + 258#64
    rw [BitVec.add_assoc]
    rfl
  have load88 : LoadGranted initial ((operation 88).readAddress s88.registers) := by
    change LoadGranted initial (some (s88.registers .stack + 0#64))
    rw [stack88]
    exact frameLoadGrant entry (offset := 0) (by decide) (by decide)
  obtain ⟨s89, e89⟩ := continueAt entry 88 e88.reached
    (by intro h; cases h) rfl load88 (noStore initial) True.intro (by intro h; cases h) edge88 stack88
  have restored88 : s89.registers .ra = original .ra := by
    rw [e89.registers]
    change mappedBytes (memoryView place s88.machine) (s88.registers .stack + 0#64) 8 = _
    rw [stack88]
    exact saved88 ⟨0, by decide⟩
  have stack89 : s89.registers .stack = localBase initial :=
    (congrFun e89.registers .stack).trans stack88
  have saved89 := saved88.sameMemory e89.memory
  have edge89 : nextPC base 89 s89.registers = sitePC base 90 := by
    change (base + 258#64) + 2#64 = base + 260#64
    rw [BitVec.add_assoc]
    rfl
  have load89 : LoadGranted initial ((operation 89).readAddress s89.registers) := by
    change LoadGranted initial (some (s89.registers .stack + 8#64))
    rw [stack89]
    exact frameLoadGrant entry (offset := 8) (by decide) (by decide)
  obtain ⟨s90, e90⟩ := continueAt entry 89 e89.reached
    (by intro h; cases h) rfl load89 (noStore initial) True.intro (by intro h; cases h) edge89 stack89
  have restored89 : s90.registers .s1 = original .s1 := by
    rw [e90.registers]
    change mappedBytes (memoryView place s89.machine) (s89.registers .stack + 8#64) 8 = _
    rw [stack89]
    exact saved89 ⟨1, by decide⟩
  have stack90 : s90.registers .stack = localBase initial :=
    (congrFun e90.registers .stack).trans stack89
  have saved90 := saved89.sameMemory e90.memory
  have edge90 : nextPC base 90 s90.registers = sitePC base 91 := by
    change (base + 260#64) + 2#64 = base + 262#64
    rw [BitVec.add_assoc]
    rfl
  have load90 : LoadGranted initial ((operation 90).readAddress s90.registers) := by
    change LoadGranted initial (some (s90.registers .stack + 16#64))
    rw [stack90]
    exact frameLoadGrant entry (offset := 16) (by decide) (by decide)
  obtain ⟨s91, e91⟩ := continueAt entry 90 e90.reached
    (by intro h; cases h) rfl load90 (noStore initial) True.intro (by intro h; cases h) edge90 stack90
  have restored90 : s91.registers .s2 = original .s2 := by
    rw [e91.registers]
    change mappedBytes (memoryView place s90.machine) (s90.registers .stack + 16#64) 8 = _
    rw [stack90]
    exact saved90 ⟨2, by decide⟩
  have stack91 : s91.registers .stack = localBase initial :=
    (congrFun e91.registers .stack).trans stack90
  have saved91 := saved90.sameMemory e91.memory
  have edge91 : nextPC base 91 s91.registers = sitePC base 92 := by
    change (base + 262#64) + 2#64 = base + 264#64
    rw [BitVec.add_assoc]
    rfl
  have load91 : LoadGranted initial ((operation 91).readAddress s91.registers) := by
    change LoadGranted initial (some (s91.registers .stack + 24#64))
    rw [stack91]
    exact frameLoadGrant entry (offset := 24) (by decide) (by decide)
  obtain ⟨s92, e92⟩ := continueAt entry 91 e91.reached
    (by intro h; cases h) rfl load91 (noStore initial) True.intro (by intro h; cases h) edge91 stack91
  have restored91 : s92.registers .s3 = original .s3 := by
    rw [e92.registers]
    change mappedBytes (memoryView place s91.machine) (s91.registers .stack + 24#64) 8 = _
    rw [stack91]
    exact saved91 ⟨3, by decide⟩
  have stack92 : s92.registers .stack = localBase initial :=
    (congrFun e92.registers .stack).trans stack91
  have saved92 := saved91.sameMemory e92.memory
  have edge92 : nextPC base 92 s92.registers = sitePC base 93 := by
    change (base + 264#64) + 2#64 = base + 266#64
    rw [BitVec.add_assoc]
    rfl
  have load92 : LoadGranted initial ((operation 92).readAddress s92.registers) := by
    change LoadGranted initial (some (s92.registers .stack + 32#64))
    rw [stack92]
    exact frameLoadGrant entry (offset := 32) (by decide) (by decide)
  obtain ⟨s93, e93⟩ := continueAt entry 92 e92.reached
    (by intro h; cases h) rfl load92 (noStore initial) True.intro (by intro h; cases h) edge92 stack92
  have restored92 : s93.registers .s4 = original .s4 := by
    rw [e93.registers]
    change mappedBytes (memoryView place s92.machine) (s92.registers .stack + 32#64) 8 = _
    rw [stack92]
    exact saved92 ⟨4, by decide⟩
  have stack93 : s93.registers .stack = localBase initial :=
    (congrFun e93.registers .stack).trans stack92
  have saved93 := saved92.sameMemory e93.memory
  have edge93 : nextPC base 93 s93.registers = sitePC base 94 := by
    change (base + 266#64) + 2#64 = base + 268#64
    rw [BitVec.add_assoc]
    rfl
  have load93 : LoadGranted initial ((operation 93).readAddress s93.registers) := by
    change LoadGranted initial (some (s93.registers .stack + 40#64))
    rw [stack93]
    exact frameLoadGrant entry (offset := 40) (by decide) (by decide)
  obtain ⟨s94, e94⟩ := continueAt entry 93 e93.reached
    (by intro h; cases h) rfl load93 (noStore initial) True.intro (by intro h; cases h) edge93 stack93
  have restored93 : s94.registers .s5 = original .s5 := by
    rw [e94.registers]
    change mappedBytes (memoryView place s93.machine) (s93.registers .stack + 40#64) 8 = _
    rw [stack93]
    exact saved93 ⟨5, by decide⟩
  have stack94 : s94.registers .stack = localBase initial :=
    (congrFun e94.registers .stack).trans stack93
  have saved94 := saved93.sameMemory e94.memory
  have edge94 : nextPC base 94 s94.registers = sitePC base 95 := by
    change (base + 268#64) + 2#64 = base + 270#64
    rw [BitVec.add_assoc]
    rfl
  have load94 : LoadGranted initial ((operation 94).readAddress s94.registers) := by
    change LoadGranted initial (some (s94.registers .stack + 48#64))
    rw [stack94]
    exact frameLoadGrant entry (offset := 48) (by decide) (by decide)
  obtain ⟨s95, e95⟩ := continueAt entry 94 e94.reached
    (by intro h; cases h) rfl load94 (noStore initial) True.intro (by intro h; cases h) edge94 stack94
  have restored94 : s95.registers .s6 = original .s6 := by
    rw [e95.registers]
    change mappedBytes (memoryView place s94.machine) (s94.registers .stack + 48#64) 8 = _
    rw [stack94]
    exact saved94 ⟨6, by decide⟩
  have stack95 : s95.registers .stack = localBase initial :=
    (congrFun e95.registers .stack).trans stack94
  have edge95 : nextPC base 95 s95.registers = sitePC base 96 := by
    change (base + 270#64) + 2#64 = base + 272#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s96, e96⟩ := continueAt entry 95 e95.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro (by intro h; cases h) edge95
  have ra : s96.registers .ra = link initial := by
    rw [e96.registers, e95.registers, e94.registers, e93.registers, e92.registers, e91.registers, e90.registers]
    change s89.registers .ra = link initial
    rw [restored88]
    have value := known .ra
    change initial.regs.get? .x1 = _ at value
    simp [link, value]
  have edge96 : nextPC base 96 s96.registers = link initial := ra
  obtain ⟨next, finish⟩ := continueAt entry 96 e96.reached
    (by intro h; cases h) rfl (noLoad initial) (noStore initial) True.intro
    (by intro _; rw [ra]; exact entry.returnAligned) edge96 True.intro ra
  refine ⟨next, finish.reached, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨i, valid⟩ := i
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [finish.registers, e96.registers, e95.registers, e94.registers, e93.registers, e92.registers, e91.registers, e90.registers]
      exact restored88
    · rw [finish.registers, e96.registers, e95.registers, e94.registers, e93.registers, e92.registers, e91.registers]
      exact restored89
    · rw [finish.registers, e96.registers, e95.registers, e94.registers, e93.registers, e92.registers]
      exact restored90
    · rw [finish.registers, e96.registers, e95.registers, e94.registers, e93.registers]
      exact restored91
    · rw [finish.registers, e96.registers, e95.registers, e94.registers]
      exact restored92
    · rw [finish.registers, e96.registers, e95.registers]
      exact restored93
    · rw [finish.registers, e96.registers]
      exact restored94
  · rw [finish.registers, e96.registers]
    change s95.registers .stack + 208#64 = sp initial
    rw [stack95]
    change sp initial - 208#64 + 208#64 = sp initial
    exact BitVec.sub_add_cancel _ _
  · rw [finish.registers, e96.registers, e95.registers, e94.registers, e93.registers, e92.registers, e91.registers,
      e90.registers, e89.registers, e88.registers]
    change s87.registers .zero + 0#64 = 0
    rw [(Option.some.inj (r87.regs .zero)).symm]
    rfl
  · exact finish.memory.trans (e96.memory.trans (e95.memory.trans (e94.memory.trans (e93.memory.trans
      (e92.memory.trans (e91.memory.trans (e90.memory.trans (e89.memory.trans e88.memory))))))))
  · rw [finish.trace, e96.trace, e95.trace, e94.trace, e93.trace, e92.trace, e91.trace,
      e90.trace, e89.trace, e88.trace]
    simp only [List.length_append, List.length_cons, List.length_nil]
    change s87.trace.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 ≤ s87.trace.length + 10
    omega
  · rw [finish.effects, e96.effects, e95.effects, e94.effects, e93.effects, e92.effects, e91.effects,
      e90.effects, e89.effects, e88.effects]

end Discv5.ShellOpen.RISCV64.Linux
