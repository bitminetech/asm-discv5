import Proofs.Discv5ShellOpenRISCV64LinuxGuide

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site)
open Discv5.ShellNow.LinuxRISCV64 (pc link userEnvCall user_trap)

structure RunState where
  machine : Machine
  registers : Registers
  trace : List Observation
  effects : List Receipt

def begin (s : Machine) (registers : Registers) : RunState := ⟨s, registers, [], []⟩

def advance (place : Placement) (base : Address) (slot : Slot) (state : RunState) : RunState :=
  ⟨afterNative place base slot state.registers state.machine,
   nextRegisters place base slot state.registers state.machine,
   state.trace ++ [localObservation slot state.machine], state.effects⟩

structure Reached (ep : UDPEndpoint) (c : Exchange) (place : Placement) (initial : Machine) (state : RunState) (current : Address) : Prop where
  address : state.machine.regs.get? .PC = some current
  regs : agrees state.machine state.registers
  frame : Kept place initial initial state.machine
  replay : Replay place c initial initial state.trace state.effects state.machine
  peers : ∀ a b, Peer place initial a → Replay place c (patch initial a b) (patch initial a b)
    state.trace state.effects (patch state.machine a b)
  guide : Guide (layout ep initial) c.replies (pc initial) state.trace state.effects current

theorem start {ep c} {place : Placement} {initial : Machine} {rf : Registers}
    (known : agrees initial rf) (pcPresent : initial.regs.get? .PC = some (pc initial)) :
    Reached ep c place initial (begin initial rf) (pc initial) :=
  ⟨pcPresent, known, Kept.refl _ _ _, .done _, fun _ _ _ => .done _, .done _⟩

theorem advanceReached {place : Placement} {ep : UDPEndpoint} {c : Exchange} {initial : Machine} {state : RunState}
    (entry : Entry place ep initial) (slot : Slot)
    (before : Reached ep c place initial state (sitePC (pc initial) slot))
    (ordinary : (siteAt slot).instr ≠ .ECALL ()) (scalar : ordinaryInstruction (operation slot).lower = true)
    (load : LoadGranted initial ((operation slot).readAddress state.registers))
    (store : StoreGranted initial ((operation slot).writeAddress state.registers))
    (arith : ArithmeticReady (operation slot) state.registers)
    (returns : slot = 96 → Sail.BitVec.access (state.registers .ra) 0 = 0#1)
    (shape : Located (operation slot) state.registers (control (layout ep initial) c.replies slot))
    (target : nextPC (pc initial) slot state.registers =
      nextPC (pc initial) slot (control (layout ep initial) c.replies slot)) :
    Reached ep c place initial (advance place (pc initial) slot state)
      (nextPC (pc initial) slot state.registers) := by
  have even := targetEven (pc initial) entry.codeAlignment slot state.registers returns
  have step := nativeStep entry before.frame slot ordinary scalar state.registers before.regs
    before.address load store arith even
  have projection := projectedStep before.regs (p := layout ep initial) before.address shape
  have live : sitePC (pc initial) slot ≠ link initial := by
    have here : pc state.machine = sitePC (pc initial) slot := by simp [pc, before.address]
    rw [← here]
    exact step.fetched.2.2.1
  refine ⟨step.address, step.known, before.frame.trans step.frame, ?_, ?_, ?_⟩
  · simpa only [advance, List.append_nil] using before.replay.append (step.replay c)
  · intro a b peer
    have one := patchNative (c := c) (b := b) entry before.frame slot ordinary scalar state.registers
      before.regs before.address load store arith even peer
    simpa only [advance, List.append_nil] using (before.peers a b peer).append one
  · rw [target]
    simpa only [advance, List.append_nil, projection] using
      before.guide.append (.ordinary slot ordinary live (.done _))

structure Continued (ep : UDPEndpoint) (c : Exchange) (place : Placement) (initial : Machine) (slot : Slot)
    (before after : RunState) (target : Address) : Prop where
  reached : Reached ep c place initial after target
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

theorem continueAt {place : Placement} {ep : UDPEndpoint} {c : Exchange} {initial : Machine} {state : RunState}
    (entry : Entry place ep initial) (slot : Slot)
    (before : Reached ep c place initial state (sitePC (pc initial) slot))
    (ordinary : (siteAt slot).instr ≠ .ECALL ()) (scalar : ordinaryInstruction (operation slot).lower = true)
    (load : LoadGranted initial ((operation slot).readAddress state.registers))
    (store : StoreGranted initial ((operation slot).writeAddress state.registers))
    (arith : ArithmeticReady (operation slot) state.registers)
    (returns : slot = 96 → Sail.BitVec.access (state.registers .ra) 0 = 0#1)
    {target : Address} (edge : nextPC (pc initial) slot state.registers = target)
    (shape : Located (operation slot) state.registers (control (layout ep initial) c.replies slot) := by trivial)
    (controlEq : nextPC (pc initial) slot state.registers =
      nextPC (pc initial) slot (control (layout ep initial) c.replies slot) := by rfl) :
    ∃ result, Continued ep c place initial slot state result target := by
  have next := advanceReached entry slot before ordinary scalar load store arith returns shape controlEq
  exact ⟨advance place (pc initial) slot state, edge ▸ next, rfl, afterNativeMemory _ _ _ _ _, rfl, rfl⟩

end Discv5.ShellOpen.RISCV64.Linux
