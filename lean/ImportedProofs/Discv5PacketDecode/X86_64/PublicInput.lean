import ImportedProofs.Discv5PacketDecode.X86_64.DecodeEffect

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline Crypto.AES128CTR.X86_64
open Crypto.X86_64 (Environment Event ReportedAccess byteView_read64)
open Crypto.Reference (aes128CtrRequired)
open EthLibPacket.Networking.Discv5 (NodeId)
open EthLibPacket.Cryptography.Aes (Block)

structure SameInput (s t : Cpu) : Prop where
  stack : s.regs.rsp = t.regs.rsp
  packet : s.regs.rdi = t.regs.rdi
  nodeId : s.regs.rsi = t.regs.rsi
  header : s.regs.rdx = t.regs.rdx
  continuation : s.mem.readSize .q s.regs.rsp = t.mem.readSize .q t.regs.rsp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem prologue_public {s t : Cpu} (same : SameInput s t) (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    linearEvents prologue s = linearEvents prologue t := by
  simp only [linearEvents, prologue, step_save, step_reserve, step_move, liveS, liveT]
  simp [pc, Regs.set, Regs.get, same.stack, same.packet, Crypto.HMACSHA256.X86_64.localAccesses, save,
    reserve, move, loadWord, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    Ea.addr, Ea.offset, Size.bytes]

set_option maxRecDepth 12000 in
theorem exit_events_public (base : Val) {s t : Cpu} (stack : s.regs.rsp = t.regs.rsp)
    (accepted : Bool) : exitEvents base s accepted = exitEvents base t accepted := by
  unfold exitEvents
  congr 1
  refine restore_public ?_ ?_ ?_ ?_ <;> try rfl
  change (s.regs.set .rsp (privateStack s)).get .rsp = (t.regs.set .rsp (privateStack t)).get .rsp
  simp [privateStack, Regs.get, Regs.set, stack]

theorem reject_size_public {p : Program} {a b : Authority} {s t : Cpu}
    {packet : ByteList} {node : NodeId} (entryS : Entry p a s packet node)
    (entryT : Entry p b t packet node) (same : SameInput s t)
    (peerS : Environment (p.scope s packet.size)) (peerT : Environment (p.scope t packet.size))
    (tickS tickT : Nat) (bad : ¬WellSized packet) :
    ∃ outS outT events, NativeSchedule p a peerS tickS s events outS ∧
      NativeSchedule p b peerT tickT t events outT ∧
      DecodeResult p s outS packet (reference node packet.bytes) ∧
      DecodeResult p t outT packet (reference node packet.bytes) := by
  obtain ⟨outS, evS, runS, resultS, eventsS⟩ := entryS.reject_size_events peerS tickS bad
  obtain ⟨outT, evT, runT, resultT, eventsT⟩ := entryT.reject_size_events peerT tickT bad
  have sameEvents : evS = evT := by
    rw [eventsS, eventsT, prologue_public same (entryS.pc.trans entryT.pc.symm) entryS.live entryT.live,
      exit_events_public p.wrapper same.stack false]
  exact ⟨outS, outT, evS, runS, sameEvents.symm ▸ runT, resultS, resultT⟩

theorem CtrReady.public {p : Program} {a b s t : Cpu} {packet : ByteArray} {node : NodeId}
    {ivA ivB : Block} (left : CtrReady p a s packet node ivA) (right : CtrReady p b t packet node ivB)
    (same : SameInput a b) : WrapperPublic s t := by
  refine ⟨⟨left.pc.trans right.pc.symm, ?_⟩, left.capacity.trans right.capacity.symm, ?_, ?_⟩
  · intro r h
    simp only [wrapperPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · rw [left.ptr.stack, right.ptr.stack]
      exact congrArg (· - 1120#64) same.stack
    · rw [left.ptr.key, right.ptr.key]
      exact same.nodeId
    · rw [left.ptr.counter, right.ptr.counter]
      exact same.header
    · rw [left.ptr.input, right.ptr.input]
      exact congrArg (· - 1112#64) same.stack
    · rw [left.ptr.output, right.ptr.output]
      exact congrArg (fun sp : Val => sp - 1112#64 + 520#64) same.stack
  · exact (by simpa only [wrapperInputCount, ← byteView_read64] using left.input.count.trans right.input.count.symm)
  · exact (by simpa only [← byteView_read64] using left.input.offset.trans right.input.offset.symm)

theorem ctr_success_events {base : Val} (a b : WrapperInvocation base)
    (same : WrapperPublic a.cpu b.cpu)
    (room : 24 + a.input.bytes.size ≤ a.capacity) :
    wrapperSuccessEvents a.cpu = wrapperSuccessEvents b.cpu := by
  have roomA : 24 + (wrapperInputCount a.cpu).toNat ≤ (wrapperOutputCapacity a.cpu).toNat := by
    have count := a.inputEncoding.count
    rw [← byteView_read64] at count
    change wrapperInputCount a.cpu = BitVec.ofNat 64 a.input.bytes.size at count
    have limit : a.input.bytes.size < 2^64 := by
      have valid := a.regions.grants.entry.inputValid
      have extent := a.inputSize
      have layout := a.inputLayout
      change (wrapperInputRegion a.cpu a.inputExtent).base.toNat + a.inputExtent ≤ 2 ^ 64 at valid
      unfold Crypto.Reference.ByteList.WellFormed at layout
      omega
    rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt limit]
    exact room
  have roomB : 24 + (wrapperInputCount b.cpu).toNat ≤ (wrapperOutputCapacity b.cpu).toNat := by
    rwa [← same.count, ← same.capacity]
  have accessA := wrapper_success_access_of_regions base a.authority a.cpu a.regions a.key a.live a.pc
    roomA a.keyEncoding a.image a.literals
  have accessB := wrapper_success_access_of_regions base b.authority b.cpu b.regions b.key b.live b.pc
    roomB b.keyEncoding b.image b.literals
  have count (c : WrapperInvocation base) : c.input.bytes.size = (wrapperInputCount c.cpu).toNat := by
    have value := c.inputEncoding.count
    rw [← byteView_read64] at value
    change wrapperInputCount c.cpu = BitVec.ofNat 64 c.input.bytes.size at value
    have limit : c.input.bytes.size < 2^64 := by
      have valid := c.regions.grants.entry.inputValid
      have extent := c.inputSize
      have layout := c.inputLayout
      change (wrapperInputRegion c.cpu c.inputExtent).base.toNat + c.inputExtent ≤ 2 ^ 64 at valid
      unfold Crypto.Reference.ByteList.WellFormed at layout
      omega
    rw [value, BitVec.toNat_ofNat, Nat.mod_eq_of_lt limit]
  have bytes (c : WrapperInvocation base) (i : Nat) (fit : i < c.input.bytes.size) :
      c.cpu.mem.read (Crypto.ChaCha20.atByte (wrapperSource c.cpu) i) = c.input.bytes[i].toBitVec := by
    have data := c.inputEncoding.bytes ⟨i, fit⟩
    have offset := c.inputEncoding.offset
    rw [← byteView_read64] at offset
    rw [Crypto.X86_64.byteView_read] at data
    change c.cpu.mem.read (c.cpu.regs.get .rdx + BitVec.ofNat 64 (c.input.offset + i)) = _ at data
    unfold Crypto.ChaCha20.atByte wrapperSource
    rw [offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (getElem!_pos c.input.bytes i fit) ▸ data
  exact wrapper_success_public_trace base same a.pc a.live b.live roomA a.key b.key a.input.bytes b.input.bytes
    (count a) (count b) a.keyEncoding b.keyEncoding (bytes a) (bytes b) accessA accessB

set_option maxRecDepth 12000 in
theorem unmask_events_public {p : Program} {a b : Authority} {s t childS childT : Cpu}
    {packet : ByteList} {node : NodeId} {ivS ivT : Block} (entryS : Entry p a s packet node)
    (entryT : Entry p b t packet node) (same : SameInput s t)
    (readyS : CtrReady p s childS packet.bytes node ivS) (readyT : CtrReady p t childT packet.bytes node ivT) :
    unmaskEvents p s packet childS = unmaskEvents p t packet childT := by
  obtain ⟨callS, cpuS, _, _, _, fit, _⟩ := entryS.ctr_invocation readyS
  obtain ⟨callT, cpuT, _, _, _, _, _⟩ := entryT.ctr_invocation readyT
  have crypto : wrapperSuccessEvents childS = wrapperSuccessEvents childT := by
    have paired : WrapperPublic callS.cpu callT.cpu := by
      rw [cpuS, cpuT]
      exact readyS.public readyT same
    have common := ctr_success_events callS callT paired fit
    rwa [cpuS, cpuT] at common
  have prologue := prologue_public same (entryS.pc.trans entryT.pc.symm) entryS.live entryT.live
  have packetPtr : s.regs.get .rdi = t.regs.get .rdi := same.packet
  have sp : privateStack s = privateStack t := congrArg (· - 1112#64) same.stack
  simp only [unmaskEvents, maskOpeningEvents, prologue, sp, maskedCopyEvents, packetData, packetPtr, crypto,
    ivEvents, same.packet, same.header]

set_option maxRecDepth 14000 in
theorem decode_tail_events_public (p : Program) {s t : Cpu} (same : SameInput s t)
    (packet : ByteList) (node : NodeId) (iv : Block) :
    decodeTailEvents p s packet node iv = decodeTailEvents p t packet node iv := by
  have sp : privateStack s = privateStack t := congrArg (· - 1112#64) same.stack
  have plain : plaintextBase s = plaintextBase t := congrArg (· + 544#64) sp
  have exit := exit_events_public p.wrapper same.stack
  simp only [decodeTailEvents, authTailEvents, exit, plain, sp, same.header,
    nonceSetupEvents, nonceEvents, nonceCopyEvents, envelopeEvents, authLengthEvents,
    associatedIvSetupEvents, associatedIvCopyEvents, associatedDataSetupEvents, associatedDataEvents,
    associatedDataCopyEvents, authStartEvents, authRecordEvents]
  by_cases flagZero : clearFlag packet node iv = 0 <;>
    by_cases flagOne : clearFlag packet node iv = 1 <;>
    by_cases flagTwo : clearFlag packet node iv = 2 <;>
    simp [authEvents, flagZero, flagOne, flagTwo, messageAuthEvents, challengeAuthEvents, handshakeBodyEvents,
      authCopyEvents, sequenceSetupEvents, sequenceLoadEvents, sequenceDeliverEvents, recordCountEvents,
      recordSetupEvents, recordArgEvents, sp, plain, same.header]

theorem Entry.decode_public {p : Program} {a b : Authority} {s t : Cpu}
    {packet : ByteList} {node : NodeId} (entryS : Entry p a s packet node)
    (entryT : Entry p b t packet node) (same : SameInput s t)
    (peerS : Environment (p.scope s packet.size)) (peerT : Environment (p.scope t packet.size))
    (tickS tickT : Nat) :
    ∃ outS outT events, NativeSchedule p a peerS tickS s events outS ∧
      NativeSchedule p b peerT tickT t events outT ∧
      DecodeResult p s outS packet (reference node packet.bytes) ∧
      DecodeResult p t outT packet (reference node packet.bytes) := by
  by_cases size : WellSized packet
  · obtain ⟨ivS, _, _, ivValueS, maskS, readyS, savedS, childS, ctrS, openingS, _⟩ :=
      entryS.decode_start size peerS tickS
    obtain ⟨ivT, _, _, ivValueT, maskT, readyT, savedT, childT, ctrT, openingT, _⟩ :=
      entryT.decode_start size peerT tickT
    have iv : ivS = ivT := Option.some.inj (ivValueS.symm.trans ivValueT)
    obtain ⟨outS, eventsS, runS, resultS, exactS⟩ :=
      entryS.decode_after_mask peerS tickS size ivValueS maskS readyS savedS
    obtain ⟨outT, eventsT, runT, resultT, exactT⟩ :=
      entryT.decode_after_mask peerT tickT size ivValueT maskT readyT savedT
    have masked := unmask_events_public entryS entryT same ctrS ctrT
    have exactEvents : eventsS = eventsT := by
      rw [exactS, exactT, openingS, openingT, masked, iv, decode_tail_events_public p same]
    exact ⟨outS, outT, eventsS, runS, exactEvents.symm ▸ runT, resultS, resultT⟩
  · exact reject_size_public entryS entryT same peerS peerT tickS tickT size

end Discv5.PacketDecode.X86_64
