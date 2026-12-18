import Proofs.Discv5ShellOpenRISCV64LinuxChildBoundary

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

local notation "ChildEntry" => Discv5.ShellSockaddr.RISCV64.Linux.Entry
local notation "ChildRegs" => Discv5.ShellSockaddr.RISCV64.Linux.Registers

structure CallRegisters (initial : Machine) (ep : UDPEndpoint) (regs : Registers) : Prop where
  sp : regs .stack = (frame initial).base
  ra : regs .ra = childReturn (pc initial)
  endpoint : regs .a0 = endpointAddress initial
  socketFamily : regs .a1 = (family ep).toBitVec
  output : regs .a2 = sockaddrAddress initial

structure ChildArguments (initial : Machine) (ep : UDPEndpoint) (machine : Machine) : Prop where
  pc : Discv5.ShellSockaddr.RISCV64.Linux.pc machine = sockaddrBase (Discv5.ShellNow.LinuxRISCV64.pc initial)
  src : Discv5.ShellSockaddr.RISCV64.Linux.source machine = endpointAddress initial
  dst : Discv5.ShellSockaddr.RISCV64.Linux.destination machine = sockaddrAddress initial
  ra : Discv5.ShellSockaddr.RISCV64.Linux.link machine = childReturn (Discv5.ShellNow.LinuxRISCV64.pc initial)
  family : Discv5.ShellSockaddr.RISCV64.Linux.socketFamily machine = (Discv5.ShellOpen.family ep).toBitVec

theorem childArguments {ep : UDPEndpoint} {initial machine : Machine} {regs : Registers}
    (address : machine.regs.get? .PC = some (sockaddrBase (pc initial))) (known : agrees machine regs)
    (handoff : CallRegisters initial ep regs) :
    ChildArguments initial ep machine := by
  have a0 : machine.regs.get? .x10 = some (regs .a0) := known .a0
  have a1 : machine.regs.get? .x11 = some (regs .a1) := known .a1
  have a2 : machine.regs.get? .x12 = some (regs .a2) := known .a2
  have lr : machine.regs.get? .x1 = some (regs .ra) := known .ra
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Discv5.ShellSockaddr.RISCV64.Linux.pc, address, Option.getD_some]
  · simp only [Discv5.ShellSockaddr.RISCV64.Linux.source, a0, Option.getD_some, handoff.endpoint]
  · simp only [Discv5.ShellSockaddr.RISCV64.Linux.destination, a2, Option.getD_some, handoff.output]
  · simp only [Discv5.ShellSockaddr.RISCV64.Linux.link, lr, Option.getD_some, handoff.ra]
  · simp only [Discv5.ShellSockaddr.RISCV64.Linux.socketFamily, a1, Option.getD_some, handoff.socketFamily]

theorem childImageLoaded {place : Placement} {ep : UDPEndpoint}
    {initial live : Machine} (entry : Entry place ep initial)
    (stable : Kept place initial initial live) :
    ImageMapped (memoryView place live) (sockaddrBase (pc initial))
      Discv5.ShellSockaddr.RISCV64.Linux.imageBytes := by
  intro i inside
  have extent := entry.valid (sockaddrCode initial) (by simp [stableRegions, executableRegions])
  have width : i < (sockaddrCode initial).size := by
    change i < 144
    have limit : Discv5.ShellSockaddr.RISCV64.Linux.imageBytes.length ≤ 144 := by decide +kernel
    omega
  change (memoryView place live).byteAt ((sockaddrCode initial).base + BitVec.ofNat 64 i) = _
  rw [stableByte entry ⟨stable.runtime entry, stable.memory⟩
    ⟨sockaddrCode initial, by simp [stableRegions, executableRegions], offset_in_region extent width⟩]
  exact entry.sockaddrImage i inside

theorem childEntry {place : Placement} {ep : UDPEndpoint} {initial machine : Machine} {regs : Registers}
    (entry : Entry place ep initial) (kept : Kept place initial initial machine)
    (address : machine.regs.get? .PC = some (sockaddrBase (pc initial))) (known : agrees machine regs)
    (handoff : CallRegisters initial ep regs) : ChildEntry (sockaddrPlacement place machine) machine := by
  have args := childArguments address known handoff
  refine {
    boundary := ?_
    image := ?_
    width := ?_
    alignment := ?_
    inputExtent := ?_
    outputExtent := ?_
    inputAlignment := ?_
    outputAlignment := ?_
    sp := ?_
    initialPC := args.pc.symm ▸ address
    fullRegs := ?_
    returnAligned := ?_
    returnOutside := ?_
    returnExecutable := ?_ }
  · rw [args.pc, args.src, args.dst]
    exact childBoundary entry kept
  · rw [args.pc]
    exact childImageLoaded entry kept
  · rw [args.pc]
    exact entry.valid (sockaddrCode initial) (by simp [stableRegions, executableRegions])
  · exact args.pc.symm ▸ childTextAligned entry
  · rw [args.src]
    exact entry.valid (input initial) (by simp [stableRegions])
  · rw [args.dst]
    exact (sockaddrRegion entry).1
  · exact args.src.symm ▸ entry.loanAlignment (input initial) (by simp)
  · exact args.dst.symm ▸ alignedOffset
      (entry.valid (frame initial) (by simp [writableRegions]))
      (offset := 64) (width := 8) (by decide) (by change 64 + 8 ≤ 208; decide)
      (by have := frameAligned entry; omega) (by decide)
  · exact ⟨(frame initial).base, handoff.sp ▸ known .stack, frameAligned entry⟩
  · let snapshot : ChildRegs := fun g => regs (callerRegister g)
    refine ⟨snapshot, ?_⟩
    intro g
    have value := known (callerRegister g)
    cases g <;> simpa only [Discv5.ShellSockaddr.RISCV64.Linux.GPR.read, callerRegister, GPR.read, snapshot] using value
  · rw [args.ra]
    exact codeEven (Discv5.ShellNow.LinuxRISCV64.pc initial) entry.codeAlignment 164 (by decide)
  · rw [args.pc, args.ra]
    exact (childReturnValid entry).2
  · rw [args.ra]
    exact entry.exec _ ⟨code initial, by simp [executableRegions], (childReturnValid entry).1⟩

end Discv5.ShellOpen.RISCV64.Linux
