import Proofs.Discv5ShellReceiveRISCV64LinuxEndpointPublic
import Proofs.Discv5ShellReceiveRISCV64LinuxEndpointPeer
import Proofs.Discv5ShellReceiveRISCV64LinuxEndpointCall
import Equal.Discv5ShellEndpointLinuxRISCV64

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc link)

set_option maxRecDepth 15000

local notation "EG" => Discv5.ShellEndpoint.LinuxRISCV64.GPR

private theorem endpointScriptKnown {place : Discv5.ShellEndpoint.LinuxRISCV64.Placement}
    {base src dst stop : Address} {initial s t : Machine}
    {events : List Discv5.ShellEndpoint.LinuxRISCV64.Footprint}
    (script : Discv5.ShellEndpoint.LinuxRISCV64.Script place base src dst stop initial s events t)
    (existsBefore : ∃ rf, Discv5.ShellEndpoint.LinuxRISCV64.agrees s rf) :
    ∃ rf, Discv5.ShellEndpoint.LinuxRISCV64.agrees t rf := by
  induction script with
  | done => exact existsBefore
  | next _ _ _ _ _ _ _ _ step _ ih => exact ih ⟨_, step.known⟩

private theorem endpointRegisters {s t : Machine} {rf : Registers}
    (known : agrees s rf) (kept : Discv5.ShellEndpoint.LinuxRISCV64.Kept s t)
    (native : ∃ inner, Discv5.ShellEndpoint.LinuxRISCV64.agrees t inner) :
    ∃ out, agrees t out ∧
      out .stack = rf .stack ∧ out .s1 = rf .s1 ∧ out .s2 = rf .s2 ∧ out .s3 = rf .s3 ∧ out .s5 = rf .s5 := by
  obtain ⟨inner, live⟩ := native
  let out : Registers := fun g => match g with
    | .zero => inner .zero | .ra => inner .ra | .t0 => inner .t0 | .t1 => inner .t1
    | .t2 => inner .t2 | .t3 => inner .t3 | .t4 => inner .t4 | .a0 => inner .a0 | .a1 => inner .a1
    | _ => rf g
  refine ⟨out, ?_, rfl, rfl, rfl, rfl, rfl⟩
  intro g
  cases g
  all_goals first
    | exact live .zero | exact live .ra | exact live .t0 | exact live .t1 | exact live .t2
    | exact live .t3 | exact live .t4 | exact live .a0 | exact live .a1
    | (apply (kept.registers _ rfl).trans; first
       | exact known .stack | exact known .s1 | exact known .a2 | exact known .a3
       | exact known .a4 | exact known .a5 | exact known .a7 | exact known .s2
       | exact known .s3 | exact known .s4 | exact known .s5 | exact known .s6 | exact known .t6)

private theorem endpointKept {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial before after : Machine} (entry : Entry place table socket deadline initial)
    (child : Discv5.ShellEndpoint.LinuxRISCV64.Kept before after)
    (memory : ∀ a, ¬Discv5.ShellEndpoint.LinuxRISCV64.Owned (endpointPlacement place before)
      (endpointPointer initial) a → after.mem[a.toNat]? = before.mem[a.toNat]?) :
    Kept place initial before after := by
  refine ⟨?_, ?_, child.tags, child.output, child.counter, child.choice⟩
  · intro r outside
    apply child.registers r
    cases r <;> first | rfl | contradiction
  · intro a outside
    apply memory a
    rintro ⟨v, inside, alias⟩
    exact outside ⟨v, endpointWrite entry inside, alias⟩

private theorem SavedFrame.afterEndpoint {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial before after : Machine} {original : Registers}
    (entry : Entry place table socket deadline initial) (saved : SavedFrame place initial before original)
    (memory : ∀ a, ¬Discv5.ShellEndpoint.LinuxRISCV64.Owned (endpointPlacement place before)
      (endpointPointer initial) a → after.mem[a.toNat]? = before.mem[a.toNat]?) :
    SavedFrame place initial after original := by
  intro i
  apply (saved i).transfer
  intro k hk
  apply memory
  rintro ⟨v, inside, alias⟩
  have limit := i.isLt
  have fits : 16 + 8 * i.val + 8 ≤ 240 := by omega
  have stack := frameSpan entry fits k hk
  have dst := endpointInside entry inside
  have apart : v ≠ (frame initial).base + BitVec.ofNat 64 (16 + 8 * i.val) + BitVec.ofNat 64 k :=
    fun eq => entry.distinctScratch _ stack (eq ▸ dst)
  exact entry.scratchAliases _ _ (endpointWrite entry inside)
    ⟨frame initial, by simp [writableRegions], stack⟩ apart alias

structure EndpointExit (place : Placement) (initial : Machine) (original : Registers)
    (trap : Machine) (before : RunState) (reply : ReceiveCompletion) (packet : Datagram)
    (state : RunState) : Prop where
  reached : Reached place initial state (sitePC (pc initial) 65)
  arguments : Arguments initial state.registers
  saved : SavedFrame place initial state.machine original
  count : state.registers .s5 = BitVec.ofNat 64 (min packetCapacity packet.bytes.length)
  value : state.registers .a0 = (Discv5.ShellEndpoint.reference packet.sender).1
  output : Discv5.ShellEndpoint.LinuxRISCV64.readEndpoint (endpointPlacement place state.machine)
    state.machine (endpointPointer initial) = (Discv5.ShellEndpoint.reference packet.sender).2
  outsideEndpoint : ∀ p,
    ¬Discv5.ShellEndpoint.LinuxRISCV64.Owned (endpointPlacement place state.machine) (endpointPointer initial) p →
    state.machine.mem[p.toNat]? = (receiveMemory place trap reply)[p.toNat]?
  traceBound : state.trace.length ≤ before.trace.length + 49
  effects : state.effects = before.effects ++ [.receive (receiveCall place trap) reply]

theorem endpointExit {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {initial trap : Machine} {original : Registers} {before state : RunState}
    {reply : ReceiveCompletion} {packet : Datagram} (entry : Entry place table socket deadline initial)
    (recvSource : (receiveCall place trap).sender = senderPointer initial)
    (ready : EndpointReady place initial original trap before reply packet state)
    (receipt : ReceiveReceipt socket reply) (transferred : reply.reply = .transferred packet) :
    ∃ next, EndpointExit place initial original trap before reply packet next := by
  let childPlace := endpointPlacement place state.machine
  have checked : Discv5.ShellEndpoint.LinuxRISCV64.Entry childPlace state.machine :=
    endpointEntry entry ready.reached ready.arguments ready.source ready.target ready.returnPC
  have childSrc : Discv5.ShellEndpoint.LinuxRISCV64.source state.machine = senderPointer initial := by
    have known := ready.reached.regs .a0
    change state.machine.regs.get? .x10 = _ at known
    simp [Discv5.ShellEndpoint.LinuxRISCV64.source, known, ready.source]
  have childDst : Discv5.ShellEndpoint.LinuxRISCV64.destination state.machine = endpointPointer initial := by
    have known := ready.reached.regs .a1
    change state.machine.regs.get? .x11 = _ at known
    simp [Discv5.ShellEndpoint.LinuxRISCV64.destination, known, ready.target]
  have regsSource : readGPR state.machine (r 10) = senderPointer initial :=
    (readGPR_known ready.reached.regs .a0).trans ready.source
  have regsTarget : readGPR state.machine (r 11) = endpointPointer initial :=
    (readGPR_known ready.reached.regs .a1).trans ready.target
  have bytes : memoryView place state.machine = memoryView place {trap with mem := receiveMemory place trap reply} := by
    unfold memoryView
    rw [ready.memory]
  have sockaddr : Discv5.ShellEndpoint.LinuxRISCV64.fields childPlace.mapping
      (Discv5.ShellEndpoint.LinuxRISCV64.source state.machine) = ReceivedSockaddr place trap reply := by
    change Discv5.ShellEndpoint.LinuxRISCV64.fields (memoryView place state.machine) _ = _
    rw [childSrc, bytes]
    unfold ReceivedSockaddr
    have pointer : readGPR trap (r 14) = senderPointer initial := recvSource
    rw [pointer]
  obtain ⟨final, obs, completed, bound, _, _⟩ := RISCV64.Linux.discv5_shell_endpoint.equal.termination
    childPlace state.machine checked
  obtain ⟨keep, returned⟩ := RISCV64.Linux.discv5_shell_endpoint.equal.abi
    childPlace state.machine final obs checked completed
  have result := RISCV64.Linux.discv5_shell_endpoint.equal.reference childPlace state.machine final obs checked completed
  have native := (Discv5.ShellEndpoint.LinuxRISCV64.exact_completed checked completed).1
  obtain ⟨out, known, stack, cxt, deadline', event, count⟩ :=
    endpointRegisters ready.reached.regs keep (endpointScriptKnown native.script checked.fullRegs)
  have memory := (RISCV64.Linux.discv5_shell_endpoint.equal.memorySafety
    childPlace state.machine final obs checked completed).2
  rw [childDst] at memory
  have fieldsEq := receipt.sender place trap packet transferred
  change final.regs.get? .x10 = some
      (Discv5.ShellEndpoint.reference (Discv5.ShellEndpoint.LinuxRISCV64.fields childPlace.mapping
        (Discv5.ShellEndpoint.LinuxRISCV64.source state.machine))).1 ∧
    Discv5.ShellEndpoint.LinuxRISCV64.readEndpoint childPlace final
      (Discv5.ShellEndpoint.LinuxRISCV64.destination state.machine) =
      (Discv5.ShellEndpoint.reference (Discv5.ShellEndpoint.LinuxRISCV64.fields childPlace.mapping
        (Discv5.ShellEndpoint.LinuxRISCV64.source state.machine))).2 at result
  rw [sockaddr, fieldsEq, childDst] at result
  let after : RunState := ⟨final, out, state.trace ++ obs.map Observation.endpoint, state.effects⟩
  have childPC : pc state.machine = endpointBase (pc initial) := by simp [pc, ready.reached.address]
  have live : pc state.machine ≠ link initial := by
    rw [childPC]
    intro same
    apply entry.returnOutside
    apply endpointExecute
    rw [← same]
    have valid := entry.valid (endpointCode initial) (by simp [stableRegions, executableRegions])
    have first := offset_in_region valid (i := 0) (show 0 < 140 by decide)
    change (endpointCode initial).Contains (endpointBase (pc initial) + 0#64) at first
    simpa only [BitVec.add_zero] using first
  have returnExact : link state.machine = pc initial + BitVec.ofNat 64 (endpointCall + 4) := ready.returnPC
  have readSrc : readLoan place initial (readGPR state.machine (r 10)) 24 := by
    rw [regsSource]
    exact readFrameLoan entry (offset := 80) (by decide)
  have writeDst : writeLoan place initial (readGPR state.machine (r 11)) 32 := by
    rw [regsTarget]
    intro i hi
    have valid := entry.valid (eventStorage initial) (by simp [writableRegions])
    have inside := region_span valid (offset := 16) (width := 32)
      (show 16 + 32 ≤ (eventStorage initial).size from by change 48 ≤ eventCapacity; decide) i hi
    have access : inRegions (writableRegions initial) _ :=
      ⟨eventStorage initial, by simp [writableRegions], inside⟩
    exact ⟨access, entry.write _ access, entry.ordinaryBacking _ ⟨eventStorage initial, by simp [writableRegions], inside⟩⟩
  have raw := Replay.endpoint (place := place) childPlace rfl childPC live returnExact checked readSrc writeDst completed (.done final)
  have mirrored : PeerPath place initial raw :=
    .endpoint (start := childPC) (active := live) (returns := returnExact) (checked := checked)
      (source := readSrc) (target := writeDst) (child := completed) (fun _ b peer => by
        obtain ⟨authorized, done, suffix⟩ := endpointPatch peer b childPC checked readSrc writeDst completed
        exact ⟨authorized, done, fun mid pre post before after order =>
          ⟨endpointPrefixPatch peer b childPC checked readSrc writeDst completed before,
            suffix mid pre post before after order⟩⟩)
      (endpointPublic entry childPC live returnExact checked readSrc writeDst completed) (.done _)
  have reached : Reached place initial after (sitePC (pc initial) 65) := by
    change final.regs.get? .PC = some (link state.machine) at returned
    rw [ready.returnPC] at returned
    refine ⟨returned, known, ready.reached.frame.trans (endpointKept entry keep memory), ?_, ?_⟩
    · simpa only [List.append_nil] using ready.reached.replay.append raw
    · simpa only [List.append_nil] using ready.reached.peers.append mirrored
  refine ⟨after, reached, ⟨stack.trans ready.arguments.stack, cxt.trans ready.arguments.context,
    deadline'.trans ready.arguments.untilAddress, event.trans ready.arguments.event⟩,
    ready.saved.afterEndpoint entry memory, count.trans ready.count, ?_, result.2, ?_, ?_, ready.effects⟩
  · exact Option.some.inj ((known .a0).symm.trans result.1)
  · intro a disjoint
    exact (memory a disjoint).trans (congrArg (fun mem => mem[a.toNat]?) ready.memory)
  · change (state.trace ++ obs.map Observation.endpoint).length ≤ before.trace.length + 49
    rw [List.length_append, List.length_map]
    have b := ready.traceBound
    omega

end Discv5.ShellReceive.RISCV64.Linux
