import ImportedProofs.Discv5PacketDecode.X86_64.DecodeFields

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)
open Crypto.X86_64 (Environment)
open EthLibPacket.Networking.Discv5 (Authdata NodeId PROTOCOL_ID MIN_PACKET_SIZE MAX_PACKET_SIZE)
open EthLibPacket.Cryptography.Aes (Block)

def authTailEvents (p : Program) (initial : Cpu) (packet : ByteList) (node : NodeId) (iv : Block) :
    List NativeEvent :=
  (associatedIvSetupEvents p initial).map .scalar ++ (associatedIvCopyEvents p initial).map .copy ++
  (associatedDataSetupEvents p initial).map .scalar ++
  (associatedDataCopyEvents p initial (authSize (clearBytes packet node iv))).map .copy ++
  (authStartEvents p initial (clearFlag packet node iv)).map .scalar ++
  authEvents p initial (clearFlag packet node iv) (authBytes packet node iv) ++
  (exitEvents p.wrapper initial (v4Auth (clearFlag packet node iv) (authBytes packet node iv)).isSome).map .scalar

def decodeTailEvents (p : Program) (initial : Cpu) (packet : ByteList) (node : NodeId) (iv : Block) :
    List NativeEvent :=
  let bytes := clearBytes packet node iv
  let rejected := (exitEvents p.wrapper initial false).map NativeEvent.scalar
  (protocolEvents p (plaintextBase initial) (decide (bytes.take 4 ≠ PROTOCOL_ID.take 4))).map .scalar ++
    if bytes.take 6 ≠ PROTOCOL_ID then rejected else
    (versionEvents p (plaintextBase initial)).map .scalar ++
      if (bytes.drop 6).take 2 = [0, 0] then rejected else
      (nonceSetupEvents p initial).map .scalar ++ (nonceCopyEvents p initial).map .copy ++
      (envelopeEvents p initial (clearFlag packet node iv) packet.bytes.size (authSize bytes)).map .scalar ++
      if badEnvelope (clearFlag packet node iv) packet.bytes.size (authSize bytes) then rejected
      else authTailEvents p initial packet node iv

private theorem Entry.decode_auth {p : Program} {a : Authority} {initial s : Cpu}
    {packet : ByteList} {node : NodeId} {iv : Block} {nonce : Vector UInt8 12}
    (entry : Entry p a initial packet node) (peer : Environment (p.scope initial packet.size))
    {tick : Nat} {first : List NativeEvent} (prefixRun : NativeSchedule p a peer tick initial first s)
    (envelope : EnvelopeChecked p initial s packet node iv)
    (passed : ¬badEnvelope (clearFlag packet node iv) packet.bytes.size (authSize (clearBytes packet node iv)))
    (nonceBytes : Bytes s.mem (initial.regs.rdx + 16#64) nonce.toList) :
    ∃ out events, NativeSchedule p a peer tick initial events out ∧
      DecodeResult p initial out packet ((v4Auth (clearFlag packet node iv) (authBytes packet node iv)).map
        (decodedHeader packet node iv nonce)) ∧ events = first ++ authTailEvents p initial packet node iv := by
  let t := tick + first.length
  obtain ⟨aSteps, aChild, aOut, bSteps, bChild, associated, aCopy, bCopy, aRun, acRun,
    bRun, bcRun, fields, associatedFrame, exactIvSetup, exactIvCopy, exactDataSetup, exactDataCopy⟩ := entry.associated_scheduled envelope passed peer t
  let tAuth := t + aSteps.length + aCopy.length + bSteps.length + bCopy.length
  obtain ⟨dispatchSteps, dispatched, dispatchRun, ready, dispatchFrame, exactDispatch⟩ :=
    entry.auth_dispatch_stage fields peer tAuth
  obtain ⟨authSteps, authenticated, authRun, result, authFrame, exactAuth⟩ :=
    entry.auth_stage ready passed peer (tAuth + dispatchSteps.length)
  have authAndDispatch := NativeSchedule.scalar dispatchRun authRun
  have middle := NativeSchedule.scalar aRun (.copy acRun (.scalar bRun (.copy bcRun authAndDispatch)))
  have full := prefixRun.append middle
  have noHeader {off n : Nat} (fit : off + n ≤ 1064) {x : Val}
      (outside : ¬(headerRegion initial).Contains x) : ¬(headerSlice initial off n).Contains x :=
    fun h => outside (regionSlice_inside _ _ _ entry.headerPlaced fit x h)
  have shared (x : Val) (h : (p.scope initial packet.size).shared x) :
      authenticated.mem.read x = initial.mem.read x := by
    have out := entry.apart x h
    exact (authFrame x (.inl h) (noHeader (by decide) (fun q => out (.inl q)))
      (fun q => out (.inr (regionSlice_inside _ 1424 8 entry.stack_valid (by simp [stackRegion]) x q)))).trans
      ((dispatchFrame x (.inl h) (noHeader (by decide) (fun q => out (.inl q)))).trans (fields.shared x h))
  have saved (x : Val) (h : (spillRegion initial).Contains x) :
      authenticated.mem.read x = (savedMemory initial).read x :=
    (authFrame x (entry.spill_protected h) (noHeader (by decide) (entry.spill_disjoint_header h))
      (entry.spill_disjoint_slot h)).trans
      ((dispatchFrame x (entry.spill_protected h) (noHeader (by decide) (entry.spill_disjoint_header h))).trans
        (fields.spills x h))
  obtain ⟨out, last, ending, returned, kept, exactExit⟩ := entry.finish_result peer _
    ((v4Auth (clearFlag packet node iv) (authBytes packet node iv)).isSome) result.pc result.live
    result.stack result.images saved (fun x h => shared x (.inr (.inr (.inl h))))
  refine ⟨out, _, full.append ending, ⟨?_, ?_, fun x h => (kept x (.inl h)).trans (shared x h)⟩, ?_⟩
  · cases parsed : v4Auth (clearFlag packet node iv) (authBytes packet node iv) <;> simpa [parsed] using returned
  · intro header value
    cases parsed : v4Auth (clearFlag packet node iv) (authBytes packet node iv) with
    | none => simp [parsed] at value
    | some auth =>
      have chosen : decodedHeader packet node iv nonce auth = header := by simpa [parsed] using value
      rw [← chosen]
      have lowFrame (x : Val) (h : (headerSlice initial 0 40).Contains x) :
          associated.mem.read x = s.mem.read x := by
        have head : (headerRegion initial).Contains x :=
          regionSlice_inside _ 0 40 entry.headerPlaced (by simp [headerRegion]) x h
        have n : ((clearBytes packet node iv).take
            (23 + authSize (clearBytes packet node iv))).length ≤ 496 := by
          rw [List.length_take, clear_bytes_length]
          omega
        exact associatedFrame x (.inr (.inl head))
          (fun q => regionSlices_disjoint _ 0 40 528 40 entry.headerPlaced (by simp)
            (by simp [headerRegion]) x ⟨h, q⟩)
          (fun q => regionSlices_disjoint _ 0 40 568 _ entry.headerPlaced (by simp)
            (by change 568 + _ ≤ 1064; omega) x ⟨h, q⟩)
          (fun q => entry.stackHeader x ⟨regionSlice_inside _ 1424 8 entry.stack_valid
            (by simp [stackRegion]) x q, head⟩)
      exact entry.decoded_header_fields nonceBytes fields lowFrame dispatchFrame result authFrame kept parsed
  · simp only [authTailEvents, exactIvSetup, exactIvCopy, exactDataSetup, exactDataCopy,
      exactDispatch, exactAuth, exactExit, List.append_assoc]

theorem Entry.decode_after_mask {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (peer : Environment (p.scope initial packet.size)) (tick : Nat) (size : WellSized packet)
    {iv : Block} {clear : Cpu} {first : List NativeEvent}
    (ivValue : Authdata.vectorOf 16 (packet.bytes.data.toList.take 16) = some iv)
    (maskRun : NativeSchedule p a peer tick initial first clear)
    (ready : Unmasked p initial clear packet node iv)
    (saved : ∀ x, (spillRegion initial).Contains x → clear.mem.read x = (savedMemory initial).read x) :
    ∃ out events, NativeSchedule p a peer tick initial events out ∧
      DecodeResult p initial out packet (reference node packet.bytes) ∧
      events = first ++ decodeTailEvents p initial packet node iv := by
  have allowed : ¬(packet.bytes.size < MIN_PACKET_SIZE ∨ MAX_PACKET_SIZE < packet.bytes.size) := by
    change ¬(packet.bytes.size < 63 ∨ 1280 < packet.bytes.size)
    omega
  have ref : reference node packet.bytes = decodeClear packet.bytes.size iv (clearBytes packet node iv) := by
    unfold reference
    rw [if_neg allowed, ivValue]
    change decodeClear packet.bytes.size iv (EthLibPacket.Networking.Discv5.mask node iv (masked packet.bytes)) = _
    rw [unmasked_agrees]
    rfl
  rw [ref]
  obtain ⟨protocolSteps, afterProtocol, protocolRun, protocol, exactProtocol⟩ :=
    entry.protocol_stage size ready saved peer (tick + first.length)
  have testedProtocol := maskRun.append (.scalar protocolRun (.finish _ _))
  by_cases name : (clearBytes packet node iv).take 6 = PROTOCOL_ID
  swap
  · have no : decodeClear packet.bytes.size iv (clearBytes packet node iv) = none := by
      unfold decodeClear
      rw [if_pos name]
    rw [no]
    obtain ⟨out, events, run, result, exactEvents⟩ :=
      entry.finish_rejection_events peer testedProtocol (protocol.pc.trans (if_neg name))
        protocol.live protocol.stack protocol.images protocol.spills protocol.shared
    refine ⟨out, events, run, result, ?_⟩
    simp only [exactEvents, exactProtocol, decodeTailEvents, if_pos name, List.append_nil, List.append_assoc]
  obtain ⟨versionSteps, afterVersion, versionRun, version, exactVersion⟩ :=
    entry.version_stage protocol name size peer _
  have testedVersion := testedProtocol.append (.scalar versionRun (.finish _ _))
  by_cases old : ((clearBytes packet node iv).drop 6).take 2 = [0, 0]
  · have no : decodeClear packet.bytes.size iv (clearBytes packet node iv) = none := by
      unfold decodeClear
      rw [if_neg (not_not_intro name), if_pos old]
    rw [no]
    obtain ⟨out, events, run, result, exactEvents⟩ :=
      entry.finish_rejection_events peer testedVersion (version.pc.trans (if_pos old))
        version.live version.stack version.images version.spills version.shared
    refine ⟨out, events, run, result, ?_⟩
    simp only [exactEvents, exactProtocol, exactVersion, decodeTailEvents, if_neg (not_not_intro name),
      if_pos old, List.append_nil, List.append_assoc]
  obtain ⟨nonce, nonceSteps, nonceChild, afterNonce, nonceCopy, nonceValue, nonceRun, copiedNonce, _,
    noncePC, nonceReady, nonceBytes, flags, exactNonceSetup, exactNonceCopy⟩ := entry.nonce_scheduled version old size peer _
  have ranNonce := testedVersion.append (.scalar nonceRun (.copy copiedNonce (.finish _ _)))
  obtain ⟨envelopeSteps, afterEnvelope, envelopeRun, envelope, headerHeld, exactEnvelope⟩ :=
    entry.envelope_stage nonceReady noncePC flags size peer _
  have ranEnvelope := ranNonce.append (.scalar envelopeRun (.finish _ _))
  have policy := decodeClear_after_static packet.bytes.size iv (clearBytes packet node iv)
    name old (clear_flag_present packet node iv size) nonceValue
  rw [policy]
  change ∃ out events, NativeSchedule p a peer tick initial events out ∧
    DecodeResult p initial out packet
      (if badEnvelope (clearFlag packet node iv) packet.bytes.size (authSize (clearBytes packet node iv))
      then none else (v4Auth (clearFlag packet node iv) (authBytes packet node iv)).map
        (decodedHeader packet node iv nonce)) ∧ events = first ++ decodeTailEvents p initial packet node iv
  by_cases invalid : badEnvelope (clearFlag packet node iv) packet.bytes.size (authSize (clearBytes packet node iv))
  · rw [if_pos invalid]
    obtain ⟨out, events, run, result, exactEvents⟩ :=
      entry.finish_rejection_events peer ranEnvelope (envelope.pc.trans (if_pos invalid))
        envelope.live envelope.stack envelope.images envelope.spills envelope.shared
    refine ⟨out, events, run, result, ?_⟩
    simp only [exactEvents, exactProtocol, exactVersion, exactNonceSetup, exactNonceCopy, exactEnvelope,
      decodeTailEvents, if_neg (not_not_intro name), if_neg old, if_pos invalid, List.append_nil, List.append_assoc]
  · rw [if_neg invalid]
    obtain ⟨out, events, run, result, exactEvents⟩ := entry.decode_auth peer ranEnvelope envelope invalid
      (bytes_agree entry.headerPlaced headerHeld 16 (by simp [headerRegion]) nonceBytes)
    refine ⟨out, events, run, result, ?_⟩
    simp only [exactEvents, exactProtocol, exactVersion, exactNonceSetup, exactNonceCopy, exactEnvelope,
      decodeTailEvents, if_neg (not_not_intro name), if_neg old, if_neg invalid, List.append_nil, List.append_assoc]

theorem Entry.decode_call {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (peer : Environment (p.scope initial packet.size)) (tick : Nat) :
    ∃ out events, NativeSchedule p a peer tick initial events out ∧
      DecodeResult p initial out packet (reference node packet.bytes) := by
  by_cases size : WellSized packet
  · obtain ⟨iv, clear, first, ivValue, maskRun, ready, saved, _⟩ := entry.decode_start size peer tick
    obtain ⟨out, events, run, result, _⟩ := entry.decode_after_mask peer tick size ivValue maskRun ready saved
    exact ⟨out, events, run, result⟩
  · exact entry.reject_size peer tick size

end Discv5.PacketDecode.X86_64
