import Proofs.Discv5ShellReceiveRISCV64LinuxPublicOrdinary
import Proofs.Discv5ShellReceiveRISCV64LinuxPeerPath
import Proofs.Discv5ShellNowLinuxRISCV64Trap

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site)
open Discv5.ShellNow.LinuxRISCV64 (pc link userEnvCall user_trap)

structure RunState where
  machine : Machine
  registers : Registers
  trace : List Observation
  effects : List Effect

def begin (s : Machine) (registers : Registers) : RunState := ⟨s, registers, [], []⟩

def advance (place : Placement) (base : Address) (slot : Slot) (state : RunState) : RunState :=
  ⟨afterNative place base slot state.registers state.machine,
   nextRegisters place base slot state.registers state.machine,
   state.trace ++ [localObservation slot state.machine], state.effects⟩

structure Reached (place : Placement) (initial : Machine) (state : RunState) (address : Address) : Prop where
  address : state.machine.regs.get? .PC = some address
  regs : agrees state.machine state.registers
  frame : Kept place initial initial state.machine
  replay : Replay place initial initial state.trace state.effects state.machine
  peers : PeerPath place initial replay

theorem start {place : Placement} {initial : Machine} {rf : Registers}
    (known : agrees initial rf) (pcPresent : initial.regs.get? .PC = some (pc initial)) :
    Reached place initial (begin initial rf) (pc initial) :=
  ⟨pcPresent, known, Kept.refl _ _ _, .done _, .done _⟩

theorem advanceReached {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {state : RunState}
    (entry : Entry place table socket deadline initial) (slot : Slot)
    (before : Reached place initial state (sitePC (pc initial) slot))
    (ordinary : (siteAt slot).instr ≠ .ECALL ()) (scalar : ordinaryInstruction (operation slot).lower = true)
    (load : LoadGranted initial ((operation slot).readAddress state.registers))
    (store : StoreGranted initial ((operation slot).writeAddress state.registers))
    (arith : ArithmeticReady (operation slot) state.registers)
    (returns : slot = 95 → Sail.BitVec.access (state.registers .ra) 0 = 0#1) :
    Reached place initial (advance place (pc initial) slot state)
      (nextPC (pc initial) slot state.registers) := by
  have even := targetEven (pc initial) entry.codeAlignment slot state.registers returns
  have step := nativeStep entry before.frame slot ordinary scalar state.registers before.regs
    before.address load store arith even
  have patched : PeerEdge place initial state.machine
      (afterNative place (pc initial) slot state.registers state.machine)
      [localObservation slot state.machine] [] := fun _ _ peer =>
    patchNative entry before.frame slot ordinary scalar state.registers before.regs
      before.address load store arith even peer
  have head : PeerPath place initial step.replay :=
    .ordinary (i := siteAt slot) (actual := step.fetched) (notTrap := ordinary) (grant := step.granted)
      (retired := step.retired) patched
      (ordinaryPublic entry before.frame slot ordinary scalar state.registers before.regs before.address load store arith even) (.done _)
  refine ⟨step.address, step.known, before.frame.trans step.frame, ?_, ?_⟩
  · simpa only [advance, List.append_nil] using before.replay.append step.replay
  · simpa only [advance, List.append_nil] using before.peers.append head

structure Continued (place : Placement) (initial : Machine) (slot : Slot)
    (before after : RunState) (target : Address) : Prop where
  reached : Reached place initial after target
  registers : after.registers = nextRegisters place (pc initial) slot before.registers before.machine
  memory : after.machine.mem = ((operation slot).memory place before.registers before.machine).mem
  trace : after.trace = before.trace ++ [localObservation slot before.machine]
  effects : after.effects = before.effects

theorem afterNativeMemory (place : Placement) (base : Address) (slot : Slot)
    (rf : Registers) (s : Machine) :
    (afterNative place base slot rf s).mem = ((operation slot).memory place rf s).mem := by
  unfold afterNative Local.apply
  generalize dest : (operation slot).destination (memoryView place (put s .nextPC (fallthroughPC base slot)))
    rf (fallthroughPC base slot) = selected
  have effect : ((operation slot).memory place rf (put s .nextPC (fallthroughPC base slot))).mem =
      ((operation slot).memory place rf s).mem := by
    unfold Local.memory
    cases (operation slot).valueStored rf with
    | none => rfl
    | some pair => obtain ⟨address, width, value⟩ := pair; rfl
  rw [← effect]
  cases selected with
  | none => rfl
  | some pair =>
    obtain ⟨dst, value⟩ := pair
    exact dst.writeMemory _ _

theorem continueAt {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial : Machine} {state : RunState}
    (entry : Entry place table socket deadline initial) (slot : Slot)
    (before : Reached place initial state (sitePC (pc initial) slot))
    (ordinary : (siteAt slot).instr ≠ .ECALL ()) (scalar : ordinaryInstruction (operation slot).lower = true)
    (load : LoadGranted initial ((operation slot).readAddress state.registers))
    (store : StoreGranted initial ((operation slot).writeAddress state.registers))
    (arith : ArithmeticReady (operation slot) state.registers)
    (returns : slot = 95 → Sail.BitVec.access (state.registers .ra) 0 = 0#1)
    {target : Address} (edge : nextPC (pc initial) slot state.registers = target) :
    ∃ result, Continued place initial slot state result target := by
  have next := advanceReached entry slot before ordinary scalar load store arith returns
  exact ⟨advance place (pc initial) slot state, edge ▸ next, rfl, afterNativeMemory _ _ _ _ _, rfl, rfl⟩

end Discv5.ShellReceive.RISCV64.Linux
