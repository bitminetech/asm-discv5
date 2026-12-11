import Proofs.Discv5ShellSendRISCV64LinuxPreamble
import Proofs.Discv5ShellSendRISCV64LinuxChildReplay

namespace Discv5.ShellSend.RISCV64.Linux

set_option linter.unusedSimpArgs false

open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc link)

set_option maxHeartbeats 2000000

theorem branchKindOther {place : Placement} {table : DescriptorTable} {socket : Socket}
    {kind : UInt64} {initial : Machine} {completion : Completion} {state : RunState}
    {rf : Registers} (entry : Entry place table socket (.other kind) initial)
    (ready : Preamble place completion initial (.other kind) rf state) :
    ∃ after, Continued place completion initial (.other kind) 19 state after (sitePC (pc initial) 39) := by
  have kindNe : kind.toBitVec ≠ 1#64 := by
    intro same
    exact entry.wellFormed (UInt64.toBitVec_inj.mp same)
  have edge : nextPC (pc initial) 19 state.registers = sitePC (pc initial) 39 := by
    change (if (state.registers .t0 == state.registers .t1) == false
      then pc initial + 46#64 + 60#64 else pc initial + 46#64 + 4#64) = pc initial + 106#64
    rw [ready.kind, ready.one]
    change (if (kind.toBitVec == 1#64) == false then _ else _) = _
    rw [beq_eq_false_iff_ne.mpr kindNe]
    change pc initial + 46#64 + 60#64 = pc initial + 106#64
    rw [BitVec.add_assoc]
    rfl
  exact continueAt entry 19 ready.reached (by decide) rfl (fun _ h => by cases h)
    (fun _ h => by cases h) (fun h => (by decide : (19 : Slot) ≠ 49) h |>.elim) edge

structure AtChild (place : Placement) (completion : Completion) (initial : Machine) (action : Action)
    (socket : Socket) (before after : RunState) : Prop where
  reached : Reached place completion initial action after (childBase (pc initial))
  handoff : Handoff initial socket after.registers
  memory : after.machine.mem = before.machine.mem
  context : after.registers .s1 = contextAddress initial
  action : after.registers .s2 = actionAddress initial
  event : after.registers .s3 = eventAddress initial
  trace : after.trace = before.trace ++ nativePlan initial [19,20,21,22,23]
  count : after.trace.length = before.trace.length + 5
  effects : after.effects = before.effects

theorem enterChild {place : Placement} {table : DescriptorTable} {socket : Socket}
    {endpoint : Discv5.ShellSockaddr.UDPEndpoint} {payload : List UInt8}
    {initial : Machine} {completion : Completion} {state : RunState} {rf : Registers}
    (entry : Entry place table socket (.send endpoint payload) initial)
    (ready : Preamble place completion initial (.send endpoint payload) rf state) :
    ∃ after, AtChild place completion initial (.send endpoint payload) socket state after := by
  let base := pc initial
  have edge19 : nextPC base 19 state.registers = sitePC base 20 := by
    change (if (state.registers .t0 == state.registers .t1) == false
      then base + 46#64 + 60#64 else base + 46#64 + 4#64) = base + 50#64
    rw [ready.kind, ready.one]
    change base + 46#64 + 4#64 = base + 50#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s20, e20⟩ := continueAt entry 19 ready.reached (by decide) rfl
    (fun _ h => by cases h) (fun _ h => by cases h) (fun h => (by decide : (19 : Slot) ≠ 49) h |>.elim) edge19
  have edge20 : nextPC base 20 s20.registers = sitePC base 21 := by
    change base + 50#64 + 4#64 = base + 54#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s21, e21⟩ := continueAt entry 20 e20.reached (by decide) rfl
    (fun _ h => by cases h) (fun _ h => by cases h) (fun h => (by decide : (20 : Slot) ≠ 49) h |>.elim) edge20
  have context21 : s21.registers .s1 = contextAddress initial := by
    rw [e21.registers, e20.registers]
    exact ready.context
  have grant21 : LoadGranted initial (.send endpoint payload) ((operation 21).readAddress s21.registers) := by
    change LoadGranted initial (.send endpoint payload) (some (s21.registers .s1 + 8#64))
    rw [context21]
    exact readWordGrant entry (region := context initial) (by simp) (entry.loanAlignment _ (by simp))
      (offset := 8) (by decide) (show 16 ≤ 64 by decide)
  have family : WordAt place s21.machine (contextAddress initial + 8#64) socket.family.toBitVec := by
    exact WordAt.immutable entry (by simp [immutable]) e21.reached.frame
      (wordSpan (entry.valid (context initial) (by simp [immutable])) (offset := 8) (show 16 ≤ 64 by decide))
      entry.socketEncoding.2
  have edge21 : nextPC base 21 s21.registers = sitePC base 22 := by
    change base + 54#64 + 2#64 = base + 56#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s22, e22⟩ := continueAt entry 21 e21.reached (by decide) rfl grant21
    (fun _ h => by cases h) (fun h => (by decide : (21 : Slot) ≠ 49) h |>.elim) edge21
  have edge22 : nextPC base 22 s22.registers = sitePC base 23 := by
    change base + 56#64 + 2#64 = base + 58#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s23, e23⟩ := continueAt entry 22 e22.reached (by decide) rfl
    (fun _ h => by cases h) (fun _ h => by cases h) (fun h => (by decide : (22 : Slot) ≠ 49) h |>.elim) edge22
  have edge23 : nextPC base 23 s23.registers = childBase base := by
    change base + 58#64 + (-778#64) = base - 720#64
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  obtain ⟨s24, e24⟩ := continueAt entry 23 e23.reached (by decide) rfl
    (fun _ h => by cases h) (fun _ h => by cases h) (fun h => (by decide : (23 : Slot) ≠ 49) h |>.elim) edge23
  have stack : s24.registers .stack = (frame initial).base := by
    rw [e24.registers, e23.registers, e22.registers, e21.registers, e20.registers]
    exact ready.stack
  have contextEq : s24.registers .s1 = contextAddress initial := by
    rw [e24.registers, e23.registers, e22.registers]
    exact context21
  have actionEq : s24.registers .s2 = actionAddress initial := by
    rw [e24.registers, e23.registers, e22.registers, e21.registers, e20.registers]
    exact ready.actionAddress
  have eventEq : s24.registers .s3 = eventAddress initial := by
    rw [e24.registers, e23.registers, e22.registers, e21.registers, e20.registers]
    exact ready.event
  have linkEq : s24.registers .ra = childReturn base := by
    rw [e24.registers]
    change base + 58#64 + 4#64 = base + 62#64
    rw [BitVec.add_assoc]
    rfl
  have endpointEq : s24.registers .a0 = endpointAddress initial := by
    rw [e24.registers, e23.registers, e22.registers, e21.registers]
    change s20.registers .s2 + 16#64 = endpointAddress initial
    rw [e20.registers]
    exact congrArg (· + 16#64) ready.actionAddress
  have destEq : s24.registers .a2 = sockaddrAddress initial := by
    rw [e24.registers, e23.registers]
    change s22.registers .stack + 64#64 = sockaddrAddress initial
    rw [e22.registers, e21.registers, e20.registers]
    exact congrArg (· + 64#64) ready.stack
  have familyEq : s24.registers .a1 = socket.family.toBitVec := by
    rw [e24.registers, e23.registers, e22.registers]
    change WordAt place s21.machine (s21.registers .s1 + 8#64) socket.family.toBitVec
    rw [context21]
    exact family
  refine ⟨s24, e24.reached, ⟨stack, linkEq, endpointEq, familyEq, destEq⟩,
    ?_, contextEq, actionEq, eventEq, ?_, ?_, ?_⟩
  · exact e24.memory.trans (e23.memory.trans (e22.memory.trans (e21.memory.trans e20.memory)))
  · have seen20 := e20.plannedTrace ready.reached (by decide) rfl rfl
    have seen21 := e21.plannedTrace e20.reached (by decide) rfl rfl
    have seen22 := e22.plannedTrace e21.reached (by decide)
      (by
        change some (s21.registers .s1 + 8#64) = some (contextAddress initial + 8#64)
        rw [context21]) rfl
    have seen23 := e23.plannedTrace e22.reached (by decide) rfl rfl
    have seen24 := e24.plannedTrace e23.reached (by decide) rfl rfl
    rw [seen24, seen23, seen22, seen21, seen20]
    simp only [nativePlan, List.map_cons, List.map_nil, List.append_assoc, List.nil_append, List.cons_append, List.append_nil]
  · rw [e24.trace, e23.trace, e22.trace, e21.trace, e20.trace]
    simp
  · exact e24.effects.trans (e23.effects.trans (e22.effects.trans (e21.effects.trans e20.effects)))

def childPlan (p : PublicAddresses) (family tag : Address) : List Observation :=
  let fields : Discv5.ShellSockaddr.RISCV64.Linux.Fields := ⟨tag, 0, 0, 0, 0⟩
  ((Discv5.ShellSockaddr.RISCV64.Linux.footprints (p.action + 16#64) (p.frame + 64#64)
    fields (Discv5.ShellSockaddr.RISCV64.Linux.route family tag)).map
      (Discv5.ShellSockaddr.RISCV64.Linux.observationAt (childBase p.base))).map .sockaddr

private theorem observationForFields (base src dst : Address)
    (first second : Discv5.ShellSockaddr.RISCV64.Linux.Fields)
    (slot : Discv5.ShellSockaddr.RISCV64.Linux.Slot) :
    let read := Discv5.ShellSockaddr.RISCV64.Linux.readAt src slot
    Discv5.ShellSockaddr.RISCV64.Linux.observationAt base
      ⟨slot, read, Discv5.ShellSockaddr.RISCV64.Linux.storeAt dst first slot⟩ =
    Discv5.ShellSockaddr.RISCV64.Linux.observationAt base
      ⟨slot, read, Discv5.ShellSockaddr.RISCV64.Linux.storeAt dst second slot⟩ := by
  unfold Discv5.ShellSockaddr.RISCV64.Linux.observationAt Discv5.ShellSockaddr.RISCV64.Linux.storeAt
  split <;> rfl

theorem childLayout {place : Placement} {table : DescriptorTable} {socket : Socket}
    {endpoint : Discv5.ShellSockaddr.UDPEndpoint} {payload : List UInt8}
    {initial : Machine} {completion : Completion} {start before after : RunState}
    (entry : Entry place table socket (.send endpoint payload) initial)
    (entered : AtChild place completion initial (.send endpoint payload) socket start before)
    (returned : ChildReturned place completion initial (.send endpoint payload) before after) :
    let layout := Discv5.ShellSockaddr.sockaddr .linux socket.family endpoint
    after.registers .a0 = BitVec.ofNat 64 layout.length ∧
    (∀ i < 32, (currentView place after.machine).byteAt (sockaddrAddress initial + BitVec.ofNat 64 i) =
      (layout.byte i).toBitVec) ∧
    after.trace = before.trace ++ childPlan (publicAddresses initial) socket.family.toBitVec (endpointTag endpoint) := by
  have args := childArguments entered.reached entered.handoff
  have input := endpointRegion entry
  have bytesStable : ∀ i < 32,
      (currentView place before.machine).byteAt (endpointAddress initial + BitVec.ofNat 64 i) =
      (currentView place initial).byteAt (endpointAddress initial + BitVec.ofNat 64 i) := by
    intro i within
    have inside := input.2 _ (offset_in_region input.1 within)
    exact congrArg (fun b => b.getD 0) (entered.reached.frame.memory _
      (entry.stableAliases (actionStorage initial (.send endpoint payload)) (by simp [immutable])
        _ ⟨_, inside, rfl⟩))
  have wordStable (offset : Nat) (fits : offset + 8 ≤ 32) :
      mappedBytes (currentView place before.machine) (endpointAddress initial + BitVec.ofNat 64 offset) 8 =
      mappedBytes (currentView place initial) (endpointAddress initial + BitVec.ofNat 64 offset) 8 := by
    apply bytesViewSame
    intro i within
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact bytesStable (offset + i) (by omega)
  have port := wordStable 0 (by decide)
  have tag := wordStable 8 (by decide)
  rw [BitVec.add_zero] at port
  have encoded : Discv5.ShellSockaddr.RISCV64.Linux.Encoded
      (childPlacement place before.machine) before.machine endpoint := by
    have old := entry.actionEncoding.2.1
    cases endpoint with
    | ipv4 host portValue =>
      simp only [Discv5.ShellSockaddr.RISCV64.Linux.Encoded, childPlacement, args.src,
        Discv5.ShellSockaddr.RISCV64.Linux.fields]
      exact ⟨old.1, tag.trans old.2.1, (congrArg (BitVec.truncate 16) port).trans old.2.2.1,
        fun i => (bytesStable (16 + (i : Fin 4).val) (by omega)).trans (old.2.2.2 i)⟩
    | ipv6 host portValue =>
      simp only [Discv5.ShellSockaddr.RISCV64.Linux.Encoded, childPlacement, args.src,
        Discv5.ShellSockaddr.RISCV64.Linux.fields]
      exact ⟨old.1, tag.trans old.2.1, (congrArg (BitVec.truncate 16) port).trans old.2.2.1,
        fun i => (bytesStable (16 + (i : Fin 16).val) (by omega)).trans (old.2.2.2 i)⟩
  have enc := returned.reference endpoint encoded
  unfold Discv5.ShellSockaddr.RISCV64.Linux.Encodes at enc
  rw [args.family, args.dst] at enc
  have family : UInt64.ofNat socket.family.toBitVec.toNat = socket.family := by
    apply UInt64.toBitVec_inj.mp
    change BitVec.ofNat 64 socket.family.toBitVec.toNat = socket.family.toBitVec
    exact BitVec.ofNat_toNat 64 _
  rw [family] at enc
  refine ⟨Option.some.inj ((returned.reached.regs .a0).symm.trans enc.1), enc.2, ?_⟩
  obtain ⟨events, completed, _, seen⟩ := returned.completed
  let placed := childPlacement place before.machine
  have admitted := childEntry entry entered.reached entered.handoff
  have actual := (Discv5.ShellSockaddr.RISCV64.Linux.exact_completed admitted completed).2
  have sameTag : (Discv5.ShellSockaddr.RISCV64.Linux.fields placed.mapping
      (Discv5.ShellSockaddr.RISCV64.Linux.source before.machine)).family = endpointTag endpoint := by
    cases endpoint <;> exact encoded.2.1
  rw [seen, actual]
  apply congrArg (before.trace ++ ·)
  unfold Discv5.ShellSockaddr.RISCV64.Linux.programTrace Discv5.ShellSockaddr.RISCV64.Linux.programEvents
  unfold childPlan
  change (List.map Observation.sockaddr
    ((Discv5.ShellSockaddr.RISCV64.Linux.footprints
      (Discv5.ShellSockaddr.RISCV64.Linux.source before.machine)
      (Discv5.ShellSockaddr.RISCV64.Linux.destination before.machine)
      (Discv5.ShellSockaddr.RISCV64.Linux.fields placed.mapping (Discv5.ShellSockaddr.RISCV64.Linux.source before.machine))
      (Discv5.ShellSockaddr.RISCV64.Linux.route (Discv5.ShellSockaddr.RISCV64.Linux.socketFamily before.machine)
        (Discv5.ShellSockaddr.RISCV64.Linux.fields placed.mapping (Discv5.ShellSockaddr.RISCV64.Linux.source before.machine)).family)).map
      (Discv5.ShellSockaddr.RISCV64.Linux.observationAt (Discv5.ShellSockaddr.RISCV64.Linux.pc before.machine)))) =
    List.map Observation.sockaddr
      ((Discv5.ShellSockaddr.RISCV64.Linux.footprints (endpointAddress initial) (sockaddrAddress initial)
        ⟨endpointTag endpoint, 0, 0, 0, 0⟩
        (Discv5.ShellSockaddr.RISCV64.Linux.route socket.family.toBitVec (endpointTag endpoint))).map
        (Discv5.ShellSockaddr.RISCV64.Linux.observationAt (childBase (pc initial))))
  rw [sameTag, args.pc, args.src, args.dst, args.family]
  simp only [Discv5.ShellSockaddr.RISCV64.Linux.footprints, List.map_map]
  apply List.map_congr_left
  intro slot _
  exact congrArg Observation.sockaddr (observationForFields _ _ _ _ _ slot)

end Discv5.ShellSend.RISCV64.Linux
