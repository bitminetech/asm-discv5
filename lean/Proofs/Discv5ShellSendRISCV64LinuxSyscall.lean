import Proofs.Discv5ShellSendRISCV64LinuxPrepareSend

namespace Discv5.ShellSend.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc)
open Discv5.ShellSockaddr (Layout sockaddr)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def plannedCall (p : PublicAddresses) (fd : Address) (payloadLength layoutLength : Nat) : Call :=
  ⟨206, fd, p.action + 56#64, BitVec.ofNat 64 payloadLength, 0, p.frame + 64#64, BitVec.ofNat 64 layoutLength⟩

def expectedCall (initial : Machine) (socket : Socket) (payload : List UInt8) (layout : Layout) : Call :=
  plannedCall (publicAddresses initial) socket.descriptor.toBitVec payload.length layout.length

def plannedSend (p : PublicAddresses) (fd : Address) (payloadLength layoutLength : Nat) : Observation :=
  .send (sendPC p.base) [(sendPC p.base, 4)] (plannedCall p fd payloadLength layoutLength)

structure Sent (place : Placement) (completion : Completion) (initial : Machine) (action : Action)
    (rf : Registers) (socket : Socket) (payload : List UInt8) (layout : Layout) (state : RunState) : Prop where
  reached : Reached place completion initial action state (sitePC (pc initial) 34)
  stack : state.registers .stack = (frame initial).base
  event : state.registers .s3 = eventAddress initial
  reply : state.registers .a0 = Linux.reply completion
  frame : SavedFrame place initial state.machine rf
  size : WordAt place state.machine (eventAddress initial) 24#64
  kind : WordAt place state.machine (eventAddress initial + 8#64) 7#64
  clean : WordAt place state.machine (eventAddress initial + 16#64) 0#64
  count : state.trace.length ≤ 67
  effects : state.effects =
    [⟨expectedCall initial socket payload layout, payload, (List.range layout.length).map layout.byte, completion⟩]

theorem readArgument {s : Machine} {rf : Registers} (known : agrees s rf) (g : GPR) :
    readGPR s (r g.number) = rf g := by
  simp only [readGPR, GPR.runRead _ _ _ (known g)]

theorem sendPacket {place : Placement} {table : DescriptorTable} {socket : Socket}
    {endpoint : Discv5.ShellSockaddr.UDPEndpoint} {payload : List UInt8}
    {initial : Machine} {completion : Completion} {rf : Registers} {state : RunState}
    (entry : Entry place table socket (.send endpoint payload) initial)
    (packet : PacketReady place completion initial (.send endpoint payload) rf (sockaddr .linux socket.family endpoint) state)
    (supported : (sockaddr .linux socket.family endpoint).length ≠ 0) :
    ∃ after, Sent place completion initial (.send endpoint payload) rf socket payload (sockaddr .linux socket.family endpoint) after ∧
      after.trace = state.trace ++ nativePlan initial [24,25,26,27,28,29,30,31,32] ++
        [plannedSend (publicAddresses initial) socket.descriptor.toBitVec payload.length
          (sockaddr .linux socket.family endpoint).length] := by
  let base := pc initial
  let layout := sockaddr .linux socket.family endpoint
  obtain ⟨s26, branch⟩ := branchPacket entry packet (lengthBound socket endpoint)
  rw [if_neg supported] at branch
  have baseAction : (actionStorage initial (.send endpoint payload)).base = actionAddress initial := rfl
  have available : 48 + 8 ≤ (actionStorage initial (.send endpoint payload)).size := by
    change 56 ≤ 56 + payload.length
    omega
  have validAction := entry.valid (actionStorage initial (.send endpoint payload)) (by simp [immutable])
  have edge26 : nextPC base 26 s26.registers = sitePC base 27 := by
    change base + 68#64 + 2#64 = base + 70#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s27, e27⟩ := continueAt entry 26 branch.reached (by decide) rfl (fun _ h => by cases h)
    (fun _ h => by cases h) (fun h => (by decide : (26 : Slot) ≠ 49) h |>.elim) edge26
  have context27 : s27.registers .s1 = contextAddress initial := by
    rw [e27.registers]
    exact branch.context.trans packet.context
  have grant27 : LoadGranted initial (.send endpoint payload) ((operation 27).readAddress s27.registers) := by
    change LoadGranted initial (.send endpoint payload) (some (s27.registers .s1 + 0#64))
    rw [context27]
    exact readWordGrant entry (region := context initial) (by simp) (entry.loanAlignment _ (by simp))
      (offset := 0) (by decide) (show 8 ≤ 64 by decide)
  have descriptor : WordAt place s27.machine (contextAddress initial + 0#64) socket.descriptor.toBitVec := by
    have old : WordAt place initial (contextAddress initial + 0#64) socket.descriptor.toBitVec := by
      simpa only [BitVec.add_zero] using entry.socketEncoding.1
    exact old.immutable entry (by simp [immutable]) e27.reached.frame
      (wordSpan (entry.valid (context initial) (by simp [immutable])) (offset := 0) (show 8 ≤ 64 by decide))
  have edge27 : nextPC base 27 s27.registers = sitePC base 28 := by
    change base + 70#64 + 2#64 = base + 72#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s28, e28⟩ := continueAt entry 27 e27.reached (by decide) rfl grant27
    (fun _ h => by cases h) (fun h => (by decide : (27 : Slot) ≠ 49) h |>.elim) edge27
  have edge28 : nextPC base 28 s28.registers = sitePC base 29 := by
    change base + 72#64 + 4#64 = base + 76#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s29, e29⟩ := continueAt entry 28 e28.reached (by decide) rfl (fun _ h => by cases h)
    (fun _ h => by cases h) (fun h => (by decide : (28 : Slot) ≠ 49) h |>.elim) edge28
  have action29 : s29.registers .s2 = actionAddress initial := by
    rw [e29.registers, e28.registers, e27.registers]
    exact branch.action.trans packet.action
  have grant29 : LoadGranted initial (.send endpoint payload) ((operation 29).readAddress s29.registers) := by
    change LoadGranted initial (.send endpoint payload) (some (s29.registers .s2 + 48#64))
    rw [action29, ← baseAction]
    exact readWordGrant entry (region := actionStorage initial (.send endpoint payload)) (by simp)
      (entry.loanAlignment _ (by simp)) (offset := 48) (by decide) available
  have payloadWord : WordAt place s29.machine (actionAddress initial + 48#64) (BitVec.ofNat 64 payload.length) := by
    have span : Span (actionStorage initial (.send endpoint payload)) (actionAddress initial + 48#64) 8 := by
      rw [← baseAction]
      exact wordSpan validAction available
    exact WordAt.immutable entry (by simp [immutable]) e29.reached.frame span entry.actionEncoding.2.2.1
  have edge29 : nextPC base 29 s29.registers = sitePC base 30 := by
    change base + 76#64 + 4#64 = base + 80#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s30, e30⟩ := continueAt entry 29 e29.reached (by decide) rfl grant29
    (fun _ h => by cases h) (fun h => (by decide : (29 : Slot) ≠ 49) h |>.elim) edge29
  have edge30 : nextPC base 30 s30.registers = sitePC base 31 := by
    change base + 80#64 + 2#64 = base + 82#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s31, e31⟩ := continueAt entry 30 e30.reached (by decide) rfl (fun _ h => by cases h)
    (fun _ h => by cases h) (fun h => (by decide : (30 : Slot) ≠ 49) h |>.elim) edge30
  have edge31 : nextPC base 31 s31.registers = sitePC base 32 := by
    change base + 82#64 + 2#64 = base + 84#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s32, e32⟩ := continueAt entry 31 e31.reached (by decide) rfl (fun _ h => by cases h)
    (fun _ h => by cases h) (fun h => (by decide : (31 : Slot) ≠ 49) h |>.elim) edge31
  have edge32 : nextPC base 32 s32.registers = sitePC base 33 := by
    change base + 84#64 + 4#64 = base + 88#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨s33, e33⟩ := continueAt entry 32 e32.reached (by decide) rfl (fun _ h => by cases h)
    (fun _ h => by cases h) (fun h => (by decide : (32 : Slot) ≠ 49) h |>.elim) edge32
  have a7 : s33.registers .a7 = 206 := by
    rw [e33.registers]
    have zero : s32.registers .zero = 0#64 := (Option.some.inj (e32.reached.regs .zero)).symm
    change s32.registers .zero + 206#64 = 206#64
    rw [zero]
    rfl
  have a3 : s33.registers .a3 = 0 := by
    rw [e33.registers, e32.registers, e31.registers]
    have zero : s30.registers .zero = 0#64 := (Option.some.inj (e30.reached.regs .zero)).symm
    change s30.registers .zero + 0#64 = 0#64
    rw [zero]
    rfl
  have a0 : s33.registers .a0 = socket.descriptor.toBitVec := by
    rw [e33.registers, e32.registers, e31.registers, e30.registers, e29.registers, e28.registers]
    change WordAt place s27.machine (s27.registers .s1 + 0#64) socket.descriptor.toBitVec
    rw [context27]
    exact descriptor
  have a1 : s33.registers .a1 = actionAddress initial + 56#64 := by
    rw [e33.registers, e32.registers, e31.registers, e30.registers, e29.registers]
    change s28.registers .s2 + 56#64 = actionAddress initial + 56#64
    rw [e28.registers, e27.registers]
    exact congrArg (· + 56#64) (branch.action.trans packet.action)
  have a2 : s33.registers .a2 = BitVec.ofNat 64 payload.length := by
    rw [e33.registers, e32.registers, e31.registers, e30.registers]
    change WordAt place s29.machine (s29.registers .s2 + 48#64) (BitVec.ofNat 64 payload.length)
    rw [action29]
    exact payloadWord
  have a4 : s33.registers .a4 = sockaddrAddress initial := by
    rw [e33.registers, e32.registers]
    change s31.registers .stack + 64#64 = sockaddrAddress initial
    rw [e31.registers, e30.registers, e29.registers, e28.registers, e27.registers]
    exact congrArg (· + 64#64) (branch.stack.trans packet.stack)
  have a5 : s33.registers .a5 = BitVec.ofNat 64 layout.length := by
    rw [e33.registers, e32.registers, e31.registers, e30.registers, e29.registers, e28.registers, e27.registers]
    exact branch.value.trans packet.length
  have stack : s33.registers .stack = (frame initial).base := by
    rw [e33.registers, e32.registers, e31.registers, e30.registers, e29.registers, e28.registers, e27.registers]
    exact branch.stack.trans packet.stack
  have s3 : s33.registers .s3 = eventAddress initial := by
    rw [e33.registers, e32.registers, e31.registers, e30.registers, e29.registers, e28.registers, e27.registers]
    exact branch.event.trans packet.event
  have call : arguments s33.machine = expectedCall initial socket payload layout := by
    change Call.mk (readGPR s33.machine (r GPR.a7.number)) (readGPR s33.machine (r GPR.a0.number))
      (readGPR s33.machine (r GPR.a1.number)) (readGPR s33.machine (r GPR.a2.number))
      (readGPR s33.machine (r GPR.a3.number)) (readGPR s33.machine (r GPR.a4.number))
      (readGPR s33.machine (r GPR.a5.number)) = _
    rw [readArgument e33.reached.regs .a7, readArgument e33.reached.regs .a0,
      readArgument e33.reached.regs .a1, readArgument e33.reached.regs .a2,
      readArgument e33.reached.regs .a3, readArgument e33.reached.regs .a4,
      readArgument e33.reached.regs .a5, a7, a0, a1, a2, a3, a4, a5]
    rfl
  have memory : s33.machine.mem = state.machine.mem :=
    e33.memory.trans (e32.memory.trans (e31.memory.trans (e30.memory.trans
      (e29.memory.trans (e28.memory.trans (e27.memory.trans branch.memory))))))
  have payloadBytes : readBytes place s33.machine (actionAddress initial + 56#64) payload.length = payload := by
    refine Eq.trans ?_ entry.actionEncoding.2.2.2
    unfold readBytes
    apply List.map_congr_left
    intro i member
    have bound := List.mem_range.mp member
    rw [← baseAction]
    let address := (actionStorage initial (.send endpoint payload)).base + 56#64 + BitVec.ofNat 64 i
    have span : Span (actionStorage initial (.send endpoint payload))
        ((actionStorage initial (.send endpoint payload)).base + BitVec.ofNat 64 56) payload.length :=
      region_span validAction (Nat.le_refl _)
    have same := e33.reached.frame.memory (place.backing address)
      (entry.stableAliases (actionStorage initial (.send endpoint payload)) (by simp [immutable])
        _ ⟨address, span i bound, rfl⟩)
    exact congrArg (fun octet => UInt8.ofBitVec (octet.getD 0)) same
  have destBytes : readBytes place s33.machine (sockaddrAddress initial) layout.length =
      (List.range layout.length).map layout.byte := by
    unfold readBytes
    apply List.map_congr_left
    intro i member
    have same := packet.bytes i (Nat.lt_of_lt_of_le (List.mem_range.mp member) (lengthBound socket endpoint))
    change UInt8.ofBitVec (s33.machine.mem[(place.backing (sockaddrAddress initial + BitVec.ofNat 64 i)).toNat]?.getD 0)
      = layout.byte i
    rw [memory]
    exact (congrArg UInt8.ofBitVec same).trans (UInt8.ofBitVec_toBitVec _)
  have effect : transferred place s33.machine completion =
      ⟨expectedCall initial socket payload layout, payload, (List.range layout.length).map layout.byte, completion⟩ := by
    unfold transferred
    rw [call]
    have payloadLength : (BitVec.ofNat 64 payload.length).toNat = payload.length :=
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := entry.wellFormed.2; omega)]
    have destLength : (BitVec.ofNat 64 layout.length).toNat = layout.length :=
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := lengthBound socket endpoint; change layout.length ≤ 32 at this; omega)]
    change Effect.mk _ (readBytes place s33.machine (actionAddress initial + 56#64) (BitVec.ofNat 64 payload.length).toNat)
      (readBytes place s33.machine (sockaddrAddress initial) (BitVec.ofNat 64 layout.length).toNat) completion = _
    rw [payloadLength, destLength, payloadBytes, destBytes]
  let after := sendState place base completion s33
  have authority : SendAuthority place initial (.send endpoint payload) (arguments s33.machine) := by
    rw [call]
    have payloadLength : (BitVec.ofNat 64 payload.length).toNat = payload.length :=
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := entry.wellFormed.2; omega)]
    have destLength : (BitVec.ofNat 64 layout.length).toNat = layout.length :=
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := lengthBound socket endpoint; change layout.length ≤ 32 at this; omega)]
    change 206#64 = 206#64 ∧ 0#64 = 0#64 ∧
      Span (actionStorage initial (.send endpoint payload)) (actionAddress initial + 56#64)
        (BitVec.ofNat 64 payload.length).toNat ∧
      (∀ i < (BitVec.ofNat 64 payload.length).toNat, place.mapping.readable
        (actionAddress initial + 56#64 + BitVec.ofNat 64 i)) ∧
      Span (frame initial) (sockaddrAddress initial) (BitVec.ofNat 64 layout.length).toNat ∧
      (∀ i < (BitVec.ofNat 64 layout.length).toNat,
        place.mapping.readable (sockaddrAddress initial + BitVec.ofNat 64 i))
    rw [payloadLength, destLength]
    have payloadSpan : Span (actionStorage initial (.send endpoint payload))
        (actionAddress initial + 56#64) payload.length := region_span validAction (Nat.le_refl _)
    have destSpan : Span (frame initial) (sockaddrAddress initial) layout.length := by
      intro i hi
      apply (sockaddrRegion entry).2
      exact offset_in_region (sockaddrRegion entry).1 (Nat.lt_of_lt_of_le hi (lengthBound socket endpoint))
    exact ⟨rfl, rfl, payloadSpan, (fun i hi => entry.read _ ⟨_, by simp, payloadSpan i hi⟩),
      destSpan, fun i hi => entry.read _ ⟨_, by simp, destSpan i hi⟩⟩
  have live := enterSend entry e33.reached a7 a3 authority
  have afterMem : after.machine.mem = state.machine.mem := memory
  have beforeEffects : s33.effects = [] := by
    rw [e33.effects, e32.effects, e31.effects, e30.effects, e29.effects, e28.effects, e27.effects,
      branch.effects, packet.effects]
  refine ⟨after, ⟨live, ?_, ?_, ?_, (fun i => (packet.frame i).sameMemory afterMem),
    packet.size.sameMemory afterMem, packet.kind.sameMemory afterMem, packet.clean.sameMemory afterMem, ?_, ?_⟩, ?_⟩
  · exact stack
  · exact s3
  · rfl
  · change (s33.trace ++ [_]).length ≤ 67
    rw [e33.trace, e32.trace, e31.trace, e30.trace, e29.trace, e28.trace, e27.trace]
    simp only [List.length_append, List.length_cons, List.length_nil, branch.count]
    have := packet.count
    omega
  · change s33.effects ++ [transferred place s33.machine completion] = _
    rw [beforeEffects, List.nil_append, effect]
  · change s33.trace ++ [.send (sendPC base) [(sendPC base, 4)] (arguments s33.machine)] = _
    rw [call]
    have seen27 := e27.plannedTrace branch.reached (by decide) rfl rfl
    have seen28 := e28.plannedTrace e27.reached (by decide) (by
      change some (s27.registers .s1 + 0#64) = some (contextAddress initial + 0#64)
      rw [context27]) rfl
    have seen29 := e29.plannedTrace e28.reached (by decide) rfl rfl
    have seen30 := e30.plannedTrace e29.reached (by decide) (by
      change some (s29.registers .s2 + 48#64) = some (actionAddress initial + 48#64)
      rw [action29]) rfl
    have seen31 := e31.plannedTrace e30.reached (by decide) rfl rfl
    have seen32 := e32.plannedTrace e31.reached (by decide) rfl rfl
    have seen33 := e33.plannedTrace e32.reached (by decide) rfl rfl
    rw [seen33, seen32, seen31, seen30, seen29, seen28, seen27, branch.trace]
    simp only [nativePlan, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc]
    rfl

end Discv5.ShellSend.RISCV64.Linux
