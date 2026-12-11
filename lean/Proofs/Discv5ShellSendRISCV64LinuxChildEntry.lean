import Proofs.Discv5ShellSendRISCV64LinuxChildBoundary

namespace Discv5.ShellSend.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc)

local notation "ChildEntry" => Discv5.ShellSockaddr.RISCV64.Linux.Entry
local notation "ChildRegs" => Discv5.ShellSockaddr.RISCV64.Linux.Registers

structure ChildArguments (initial : Machine) (socket : Socket) (machine : Machine) : Prop where
  pc : Discv5.ShellSockaddr.RISCV64.Linux.pc machine = childBase (Discv5.ShellNow.LinuxRISCV64.pc initial)
  src : Discv5.ShellSockaddr.RISCV64.Linux.source machine = endpointAddress initial
  dst : Discv5.ShellSockaddr.RISCV64.Linux.destination machine = sockaddrAddress initial
  ra : Discv5.ShellSockaddr.RISCV64.Linux.link machine = childReturn (Discv5.ShellNow.LinuxRISCV64.pc initial)
  family : Discv5.ShellSockaddr.RISCV64.Linux.socketFamily machine = socket.family.toBitVec

theorem childArguments {place : Placement} {initial : Machine} {socket : Socket}
    {state : RunState} {completion : Completion} {action : Action}
    (before : Reached place completion initial action state (childBase (Discv5.ShellNow.LinuxRISCV64.pc initial)))
    (handoff : Handoff initial socket state.registers) :
    ChildArguments initial socket state.machine := by
  have a0 : state.machine.regs.get? .x10 = some (state.registers .a0) := before.regs .a0
  have a1 : state.machine.regs.get? .x11 = some (state.registers .a1) := before.regs .a1
  have a2 : state.machine.regs.get? .x12 = some (state.registers .a2) := before.regs .a2
  have lr : state.machine.regs.get? .x1 = some (state.registers .ra) := before.regs .ra
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Discv5.ShellSockaddr.RISCV64.Linux.pc, before.address, Option.getD_some]
  · simp only [Discv5.ShellSockaddr.RISCV64.Linux.source, a0, Option.getD_some, handoff.endpoint]
  · simp only [Discv5.ShellSockaddr.RISCV64.Linux.destination, a2, Option.getD_some, handoff.output]
  · simp only [Discv5.ShellSockaddr.RISCV64.Linux.link, lr, Option.getD_some, handoff.ra]
  · simp only [Discv5.ShellSockaddr.RISCV64.Linux.socketFamily, a1, Option.getD_some, handoff.socketFamily]

theorem childImageLoaded {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial live : Machine} (entry : Entry place table socket action initial)
    (stable : Kept place initial initial live) :
    ImageMapped (currentView place live) (childBase (Discv5.ShellNow.LinuxRISCV64.pc initial))
      Discv5.ShellSockaddr.RISCV64.Linux.imageBytes := by
  intro i inside
  let address := childBase (Discv5.ShellNow.LinuxRISCV64.pc initial) + BitVec.ofNat 64 i
  have extent := entry.valid (childCode initial) (by simp [immutable])
  have width : i < (childCode initial).size := by
    change i < 144
    have limit : Discv5.ShellSockaddr.RISCV64.Linux.imageBytes.length ≤ 144 := by decide +kernel
    omega
  have codeByte : (childCode initial).Contains address := offset_in_region extent width
  have outside := entry.stableAliases (childCode initial) (by simp [immutable])
    (place.backing address) ⟨address, codeByte, rfl⟩
  change live.mem[(place.backing address).toNat]?.getD 0 = _
  rw [stable.memory _ outside]
  exact entry.childImage i inside

theorem childEntry {place : Placement} {table : DescriptorTable} {socket : Socket}
    {endpoint : Discv5.ShellSockaddr.UDPEndpoint} {payload : List UInt8}
    {initial : Machine} {completion : Completion} {state : RunState}
    (entry : Entry place table socket (.send endpoint payload) initial)
    (before : Reached place completion initial (.send endpoint payload) state (childBase (Discv5.ShellNow.LinuxRISCV64.pc initial)))
    (handoff : Handoff initial socket state.registers) :
    ChildEntry (childPlacement place state.machine) state.machine := by
  have args := childArguments before handoff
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
    initialPC := args.pc.symm ▸ before.address
    fullRegs := ?_
    returnAligned := ?_
    returnOutside := ?_
    returnExecutable := ?_ }
  · rw [args.pc, args.src, args.dst]
    exact childBoundary entry before.frame
  · rw [args.pc]
    exact childImageLoaded entry before.frame
  · rw [args.pc]
    exact entry.valid (childCode initial) (by simp [immutable])
  · exact args.pc.symm ▸ childTextAligned entry
  · rw [args.src]
    exact (endpointRegion entry).1
  · rw [args.dst]
    exact (sockaddrRegion entry).1
  · exact args.src.symm ▸ endpointAligned entry
  · exact args.dst.symm ▸ sockaddrAligned entry
  · exact ⟨(frame initial).base, handoff.sp ▸ before.regs .stack, childStackAligned entry⟩
  · let regs : ChildRegs := fun g => state.registers (callerRegister g)
    refine ⟨regs, ?_⟩
    intro g
    have value := before.regs (callerRegister g)
    cases g <;> simpa only [Discv5.ShellSockaddr.RISCV64.Linux.GPR.read, callerRegister, GPR.read, regs] using value
  · rw [args.ra]
    exact codeEven (Discv5.ShellNow.LinuxRISCV64.pc initial) entry.codeAlignment 62 (by decide)
  · rw [args.pc, args.ra]
    exact (childReturnValid entry).2
  · rw [args.ra]
    exact entry.exec _ (.inl (childReturnValid entry).1)

end Discv5.ShellSend.RISCV64.Linux
