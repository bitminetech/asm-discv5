import Proofs.Discv5ShellClockRISCV64LinuxSpill

namespace Discv5.ShellClock.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (ClockCompletion)

set_option linter.unusedSimpArgs false

private theorem assignStack_spilled (rf : Registers) (v : Address) (i : Fin 7) :
    setReg rf .stack v (spilled i) = rf (spilled i) := by
  have different : ∀ i : Fin 7, spilled i ≠ GPR.stack := by decide +kernel
  simp [setReg, different i]

def prologueTrace (s : Machine) : List Observation :=
  let event := publicEvent (pc s) (sp s) (destination s)
  [event 0] ++ prologueSpillTrace s 7 (by decide) ++ [event 8, event 9]

theorem run_prologue {p : Placement} {s : Machine} (e : Entry p s)
    (clock : ClockCompletion) (random : RandomReply) :
    ∃ t rf original trace, agrees s original ∧ Cursor p s nestedSlot rf t ∧
      rf .stack = (frame (sp s)).base ∧ rf .s1 = destination s ∧ rf .s2 = 8#64 ∧
      Saved p s t original 7 ∧ FramePreserved p s s t ∧ trace = prologueTrace s ∧
      Replay p clock random (pc s) (destination s) (link s) s trace t := by
  obtain ⟨rf, known⟩ := e.fullRegs
  have start : Cursor p s 0 rf s := by
    refine ⟨Stable.refl _ _ _, known, ?_⟩
    change s.regs.get? .PC = some (pc s + 0#64)
    simpa using e.initialPC
  have stack : rf .stack = sp s := by
    have found : s.regs.get? .x2 = some (rf .stack) := known .stack
    simp [sp, found]
  have dest : rf .a0 = destination s := by
    have found : s.regs.get? .x10 = some (rf .a0) := known .a0
    simp [destination, found]
  have zero : rf .zero = 0#64 := (Option.some.inj (known .zero)).symm
  let allocate := rf .stack + (-64 : BitVec 12).signExtend 64
  obtain ⟨atStart, _, startStep⟩ := cursorReg_at e clock random 0 1 (by decide) rf start
    (straight_to _ _ _ rfl) .stack allocate
    (run_add _ .stack .stack (rf .stack) (-64) (putNext_agrees known _ .stack))
  have frameSP : allocate = (frame (sp s)).base := by
    unfold allocate frame
    rw [stack, BitVec.sub_eq_add_neg]
    rfl
  have savedRF : (setReg rf .stack allocate) .stack = (frame (sp s)).base := by simp [setReg, frameSP]
  obtain ⟨savedState, at8, memory, frameSame, spilledTrace⟩ :=
    initial_spills e clock random _ atStart savedRF 7 (by decide)
  have inputValue : (setReg rf .stack allocate) .a0 = destination s := by simp [setReg, dest]
  obtain ⟨at9, mem8, step8⟩ := cursorReg_at e clock random 8 9 (by decide) _ at8
    (straight_to _ _ _ rfl) .s1 (destination s)
    (run_mv _ .s1 .a0 _ (inputValue ▸ putNext_agrees at8.known _ .a0))
  obtain ⟨atCall, mem9, step9⟩ := cursorReg_at e clock random 9 10 (by decide) _ at9
    (straight_to _ _ _ rfl) .s2 8#64 (run_add _ .s2 .zero 0 8 rfl)
  refine ⟨_, _, rf, _, known, atCall, ?_, ?_, ?_, ?_, ?_, ?_, startStep.append (spilledTrace.append (step8.append step9))⟩
  · simp [setReg, frameSP]
  · simp [setReg]
  · simp [setReg]
  · intro i fit
    unfold dataView
    rw [mem9, mem8, ← assignStack_spilled rf allocate i]
    exact memory i fit
  · intro a outside
    rw [mem9, mem8]
    exact frameSame a outside
  · unfold prologueTrace
    rw [plainEvent _ (sp s) (destination s) _ 0 (by decide),
      plainEvent _ (sp s) (destination s) _ 8 (by decide),
      plainEvent _ (sp s) (destination s) _ 9 (by decide)]
    simp only [List.append_assoc, List.singleton_append]
    rfl

theorem prepare_nested_registers {p : Placement} {initial s : Machine} {rf : Registers}
    (live : Cursor p initial nestedSlot rf s) :
    ∃ regs, Discv5.ShellNow.LinuxRISCV64.agrees (linkedState (pc initial) s) regs := by
  let linkReg := setReg rf .ra (sitePC (pc initial) 11)
  have known : agrees (linkedState (pc initial) s) linkReg := by
    exact putPC_agrees (agrees_write (putNext_agrees (putNext_agrees live.known _) _) .ra _) _
  let inner : Discv5.ShellNow.LinuxRISCV64.GPR → GPR
    | .zero => .zero | .ra => .ra | .stack => .stack | .t0 => .t0 | .t1 => .t1
    | .t2 => .t2 | .a7 => .a7 | .a0 => .a0 | .a1 => .a1
  refine ⟨fun r => linkReg (inner r), ?_⟩
  intro r
  cases r
  case zero => exact known .zero
  case ra => exact known .ra
  case stack => exact known .stack
  case t0 => exact known .t0
  case t1 => exact known .t1
  case t2 => exact known .t2
  case a7 => exact known .a7
  case a0 => exact known .a0
  case a1 => exact known .a1

end Discv5.ShellClock.RISCV64.Linux
