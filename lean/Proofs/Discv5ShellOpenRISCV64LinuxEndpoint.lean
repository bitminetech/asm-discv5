import Proofs.Discv5ShellOpenRISCV64LinuxEndpointOutput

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

variable {ep : UDPEndpoint} {c : Exchange} {place : Placement} {s : Machine}
  {rf : Registers} {state after : RunState} {slot : Slot} {v : Surface}
  {log : List Receipt} {bound : Nat}


open Discv5.ShellEndpoint (Sockaddr)

theorem runEndpoint {initial : Machine} (entry : Entry place ep initial)
    (ready : AtEndpoint ep c place initial rf state log bound)
    (bytes : NameBytes place initial c) {addr : Sockaddr} (reply : c.replies.name = .ok addr) :
    ∃ after, Cursor ep c place initial rf after 78 (withEndpoint ep (Discv5.ShellEndpoint.reference addr).2)
      log (bound + 32) ∧ after.registers .s4 = state.registers .s4 := by
  let childPlace := endpointPlacement place state.machine
  have checked : Discv5.ShellEndpoint.LinuxRISCV64.Entry childPlace state.machine :=
    endpointEntry entry ready.reached ready.stack ready.arg0 ready.arg1 ready.returnPC
  have childSrc : Discv5.ShellEndpoint.LinuxRISCV64.source state.machine = senderPointer initial := by
    have known := ready.reached.regs .a0
    change state.machine.regs.get? .x10 = _ at known
    simp [Discv5.ShellEndpoint.LinuxRISCV64.source, known, ready.arg0]
  have childDst : Discv5.ShellEndpoint.LinuxRISCV64.destination state.machine = endpointPointer initial := by
    have known := ready.reached.regs .a1
    change state.machine.regs.get? .x11 = _ at known
    simp [Discv5.ShellEndpoint.LinuxRISCV64.destination, known, ready.arg1]
  have regsSource : readGPR state.machine (r 10) = senderPointer initial :=
    (readGPR_known ready.reached.regs .a0).trans ready.arg0
  have regsTarget : readGPR state.machine (r 11) = endpointPointer initial :=
    (readGPR_known ready.reached.regs .a1).trans ready.arg1
  obtain ⟨fam, v6, payload⟩ := endpointBytes ready bytes reply
  have childPC : pc state.machine = endpointBase (pc initial) := by simp [pc, ready.reached.address]
  have shape : NameShape (layout ep initial) c.replies childPlace state.machine := by
    refine ⟨childPC, ready.returnPC, childSrc, childDst, addr, reply, ?_, ?_⟩
    · rw [childSrc]; exact fam
    · rw [childSrc]; exact v6
  obtain ⟨final, obs, completed, size, _, _⟩ := RISCV64.Linux.discv5_shell_endpoint.equal.termination
    childPlace state.machine checked
  obtain ⟨keep, returned⟩ := RISCV64.Linux.discv5_shell_endpoint.equal.abi
    childPlace state.machine final obs checked completed
  have result := RISCV64.Linux.discv5_shell_endpoint.equal.reference childPlace state.machine final obs checked completed
  have native := (Discv5.ShellEndpoint.LinuxRISCV64.exact_completed checked completed).1
  obtain ⟨out, known, stack, src, ctx, event, fd⟩ :=
    endpointRegisters ready.reached.regs keep (endpointScriptKnown native.script checked.fullRegs)
  have memory := (RISCV64.Linux.discv5_shell_endpoint.equal.memorySafety
    childPlace state.machine final obs checked completed).2
  rw [childDst] at memory
  change final.regs.get? .x10 = some
      (Discv5.ShellEndpoint.reference (Discv5.ShellEndpoint.LinuxRISCV64.fields childPlace.mapping
        (Discv5.ShellEndpoint.LinuxRISCV64.source state.machine))).1 ∧
    Discv5.ShellEndpoint.LinuxRISCV64.readEndpoint childPlace final
      (Discv5.ShellEndpoint.LinuxRISCV64.destination state.machine) =
      (Discv5.ShellEndpoint.reference (Discv5.ShellEndpoint.LinuxRISCV64.fields childPlace.mapping
        (Discv5.ShellEndpoint.LinuxRISCV64.source state.machine))).2 at result
  rw [childSrc, childDst] at result
  let after : RunState := ⟨final, out, state.trace ++ obs.map Observation.endpoint, state.effects⟩
  have live : endpointBase (pc initial) ≠ link initial :=
    childLive entry (region := endpointCode initial) (by simp [executableRegions]) (by change 0 < 140; decide)
  have active : pc state.machine ≠ link initial := fun eq => live (childPC.symm.trans eq)
  have readSrc : readLoan place initial (readGPR state.machine (r 10)) 24 := by
    rw [regsSource]
    exact stackRead entry 64 24 (by decide)
  have writeDst : writeLoan place initial (readGPR state.machine (r 11)) 32 := by
    rw [regsTarget]
    intro i hi
    have valid := entry.valid (eventStorage initial) (by simp [writableRegions])
    have inside := region_span valid (offset := 24) (width := 32)
      (show 24 + 32 ≤ (eventStorage initial).size from by change 56 ≤ 56; decide) i hi
    have access : inRegions (writableRegions initial) _ :=
      ⟨eventStorage initial, by simp [writableRegions], inside⟩
    exact ⟨access, entry.write _ access, entry.ordinaryBacking _ ⟨eventStorage initial, by simp [writableRegions], inside⟩⟩
  have edge := Replay.endpoint (c := c) _ rfl childPC active ready.returnPC checked readSrc writeDst completed (.done _)
  have reached : Reached ep c place initial after (sitePC (pc initial) 78) := by
    change final.regs.get? .PC = some (link state.machine) at returned
    rw [ready.returnPC] at returned
    refine ⟨returned, known, ready.reached.frame.trans (endpointKept entry keep memory), ?_, ?_, ?_⟩
    · simpa only [after, List.append_nil] using ready.reached.replay.append edge
    · intro a b peer
      simpa only [after, List.append_nil] using (ready.reached.peers a b peer).append
        (endpointPatch peer b childPC active ready.returnPC checked readSrc writeDst completed)
    · simpa only [after, List.append_nil] using ready.reached.guide.append
        (.endpoint live checked shape completed (.done _))
  refine ⟨after, ⟨reached, stack.trans ready.stack, src.trans ready.source,
    ctx.trans ready.ctx, event.trans ready.event, ready.saved.afterEndpoint entry memory,
    tailAfterEndpoint entry ready.tail memory, ?_, ready.receipts, ?_⟩, fd⟩
  · apply endpointOutput entry ready.output memory
    rw [← payload]
    exact result.2
  · simp only [after, List.length_append, List.length_map]
    exact Nat.add_le_add ready.budget size


end Discv5.ShellOpen.RISCV64.Linux
