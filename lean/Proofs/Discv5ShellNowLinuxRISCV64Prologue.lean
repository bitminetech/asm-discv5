import Proofs.Discv5ShellNowLinuxRISCV64Clock

namespace Discv5.ShellNow.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine granulesAt)

def plainObservation (base : Address) (i : Slot) (read : Option (Address × Nat) := none) : Observation :=
  ⟨sitePC base i, granulesAt (sitePC base i) (siteAt i).encoding, read, none, []⟩

def prologueTrace (base : Address) : List Observation :=
  [plainObservation base 0, plainObservation base 1, plainObservation base 2, plainObservation base 3]

theorem straight_to (base : Address) (i j : Slot)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    straight base i = sitePC base j := by
  unfold straight sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

theorem run_prologue {place : Placement} {initial : Machine} (entry : Entry place initial) (c : ClockCompletion) :
    ∃ ready rf, Cursor place initial 4 rf ready ∧ rf .a7 = 113#64 ∧ rf .a0 = 1#64 ∧
      rf .a1 = (timespec (sp initial)).base ∧ rf .stack = (timespec (sp initial)).base ∧
      rf .ra = link initial ∧ rf .zero = 0#64 ∧ ready.mem = initial.mem ∧
      Replay place c (pc initial) (sp initial) (link initial) initial (prologueTrace (pc initial)) ready := by
  obtain ⟨rf, known⟩ := entry.registers
  have zero : rf .zero = 0#64 := (Option.some.inj (known .zero)).symm
  have stack : rf .stack = sp initial := by
    have s : initial.regs.get? .x2 = some (rf .stack) := known .stack
    simp only [sp, s, Option.getD_some]
  have ret : rf .ra = link initial := by
    have s : initial.regs.get? .x1 = some (rf .ra) := known .ra
    simp only [link, s, Option.getD_some]
  have enter : Cursor place initial 0 rf initial := by
    refine ⟨Stable.refl _ _ _, known, ?_⟩
    change initial.regs.get? .PC = some (pc initial + 0#64)
    simpa using entry.initialPC
  have p0 := step_register (c := c) entry 0 1 rf enter (by decide) (straight_to _ _ _ rfl)
    .stack (rf .stack + (-16 : BitVec 12).signExtend 64) (by decide)
    (run_add _ rf (putNext_agrees known _) .stack .stack (-16))
  obtain ⟨there1, mem0, step0⟩ := p0
  have p1 := step_register (c := c) entry 1 2 _ there1 (by decide) (straight_to _ _ _ rfl)
    .a0 (_ + 1#64) (by decide)
    (run_add _ _ (putNext_agrees there1.known _) .a0 .zero 1)
  obtain ⟨there2, mem1, step1⟩ := p1
  have p2 := step_register (c := c) entry 2 3 _ there2 (by decide) (straight_to _ _ _ rfl)
    .a1 (_ + _) (by decide)
    (run_binaryAdd _ _ (putNext_agrees there2.known _) .a1 .zero .stack)
  obtain ⟨there3, mem2, step2⟩ := p2
  have p3 := step_register (c := c) entry 3 4 _ there3 (by decide) (straight_to _ _ _ rfl)
    .a7 (_ + 113#64) (by decide)
    (run_add _ _ (putNext_agrees there3.known _) .a7 .zero 113)
  obtain ⟨there4, mem3, step3⟩ := p3
  refine ⟨_, _, there4, ?_, ?_, ?_, ?_, ?_, ?_, mem3.trans (mem2.trans (mem1.trans mem0)), ?_⟩
  · simp [setReg, zero]
  · simp [setReg, zero]
  · simp [setReg, zero, stack, timespec, BitVec.sub_eq_add_neg]
  · simp [setReg, stack, timespec, BitVec.sub_eq_add_neg]
  · simp [setReg, ret]
  · simp [setReg, zero]
  · exact step0.append (step1.append (step2.append step3))

end Discv5.ShellNow.LinuxRISCV64
