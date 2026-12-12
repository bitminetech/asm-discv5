import ImportedProofs.Discv5PacketDecode.X86_64.NativeSchedule

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event byteView)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLibPacket.Networking.Discv5 (Authdata NodeId)
open EthLibPacket.Cryptography.Aes (Block)

def ProtectedCopyFrame (p : Program) (initial : Cpu) (packet : ByteList)
    (before after : Mem) (off n : Nat) : Prop :=
  ∀ x, (p.scope initial packet.size).protected x → ¬(headerSlice initial off n).Contains x →
    ¬(childSlot initial).Contains x → after.read x = before.read x

theorem Entry.plain_after_copy {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    {before after : Mem} {off n : Nat} (fits : off + n ≤ 1064)
    (prior : Bytes before (plaintextBase initial) (clearBytes packet node iv))
    (frame : ProtectedCopyFrame p initial packet before after off n) :
    Bytes after (plaintextBase initial) (clearBytes packet node iv) := by
  intro i hi
  let r := clearSlice initial 0 496
  have room : i < 496 := by
    rw [clear_bytes_length] at hi
    have bound := Nat.min_le_left 496 (packet.bytes.size - 16)
    omega
  have rValid : r.Valid := regionSlice_valid _ 1976 496 entry.stack_valid (by change 2472 ≤ 2544; decide)
  have inside := caller_region_contains_offset r rValid i room
  rw [show r.base = plaintextBase initial from (clear_slice_base initial 0 496).trans (BitVec.add_zero _)] at inside
  have guard := regionSlice_inside _ 1976 496 entry.stack_valid (by change 2472 ≤ 2544; decide) _ inside
  have avoid := entry.stack_avoids_header_copy (by decide : 1976 + 496 ≤ 2544)
    (by decide : 1432 ≤ 1976) fits inside
  exact (frame _ (.inr (.inr guard)) avoid.1 avoid.2).trans (prior i hi)

theorem Entry.header_after_copy {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    {before after : Mem} {dst written off n : Nat}
    (fits : dst + written ≤ 1064) (held : off + n ≤ 1064) (apart : off + n ≤ dst ∨ dst + written ≤ off)
    (frame : ProtectedCopyFrame p initial packet before after dst written)
    (x : Val) (hx : (headerSlice initial off n).Contains x) : after.read x = before.read x := by
  have inside := regionSlice_inside _ _ _ entry.headerPlaced held x hx
  refine frame x (.inr (.inl inside)) ?_ ?_
  · intro hit
    rcases apart with h | h
    · exact regionSlices_disjoint _ off n dst written entry.headerPlaced h fits x ⟨hx, hit⟩
    · exact regionSlices_disjoint _ dst written off n entry.headerPlaced h held x ⟨hit, hx⟩
  · exact fun hit => entry.stackHeader x
      ⟨regionSlice_inside _ 1424 8 entry.stack_valid (by change 1432 ≤ 2544; decide) x hit, inside⟩

theorem Entry.header_bytes_after_copy {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    {before after : Mem} {dst written off : Nat} {bytes : List UInt8}
    (fits : dst + written ≤ 1064) (held : off + bytes.length ≤ 1064)
    (apart : off + bytes.length ≤ dst ∨ dst + written ≤ off)
    (frame : ProtectedCopyFrame p initial packet before after dst written)
    (prior : Bytes before (initial.regs.rdx + BitVec.ofNat 64 off) bytes) :
    Bytes after (initial.regs.rdx + BitVec.ofNat 64 off) bytes := by
  intro i hi
  have valid : (headerSlice initial off bytes.length).Valid :=
    regionSlice_valid _ _ _ entry.headerPlaced held
  have hx := caller_region_contains_offset (headerSlice initial off bytes.length) valid i hi
  exact (entry.header_after_copy fits held apart frame _ hx).trans (prior i hi)

theorem Entry.header_word_after_copy {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    {before after : Mem} {dst written off : Nat}
    (fits : dst + written ≤ 1064) (held : off + 8 ≤ 1064) (apart : off + 8 ≤ dst ∨ dst + written ≤ off)
    (frame : ProtectedCopyFrame p initial packet before after dst written) :
    wordAt after initial.regs.rdx off = wordAt before initial.regs.rdx off := by
  apply read_word_congr
  intro i hi
  have valid : (headerSlice initial off 8).Valid := regionSlice_valid _ _ _ entry.headerPlaced held
  exact entry.header_after_copy fits held apart frame _
    (caller_region_contains_offset (headerSlice initial off 8) valid i hi)

theorem auth_slice_from_clear {packet : ByteList} {node : NodeId} {iv : Block}
    {m : Mem} {base : Val} {off n : Nat} (prior : Bytes m base (clearBytes packet node iv))
    (room : off + n ≤ authSize (clearBytes packet node iv)) :
    Bytes m (base + BitVec.ofNat 64 (23 + off)) (((authBytes packet node iv).drop off).take n) := by
  unfold authBytes
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
  exact prior.slice (23 + off) n

def handshakeBodyEvents (p : Program) (initial : Cpu) (recordLength : Nat) : List NativeEvent :=
  (recordCountEvents p initial).map .scalar ++
  (authCopyArgEvents p 645 40 5 0 3 32 ++ [callEvent p .copyHandshakeId (privateStack initial)]).map .scalar ++
  (authCopyEvents p initial 40 0 32).map .copy ++
  (authCopyArgEvents p 663 96 5 34 4 64 ++ [callEvent p .copySignature (privateStack initial)]).map .scalar ++
  (authCopyEvents p initial 96 34 64).map .copy ++
  (authCopyArgEvents p 682 160 8 98 4 33 ++ [callEvent p .copyKey (privateStack initial)]).map .scalar ++
  (authCopyEvents p initial 160 98 33).map .copy ++
  (recordSetupEvents p initial).map .scalar ++
  (authCopyEvents p initial 224 131 recordLength).map .copy

set_option maxRecDepth 16000 in
theorem Entry.handshake_auth_success {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    (ready : HandshakeChecked p initial s packet node iv) (accepts : handshakeFits (authBytes packet node iv))
    (passed : ¬badEnvelope (clearFlag packet node iv) packet.bytes.size (authSize (clearBytes packet node iv)))
    (plain : Bytes s.mem (plaintextBase initial) (clearBytes packet node iv))
    (record : EncodedByteList (byteView s.mem) (initial.regs.rdx + 200#64) ⟨324, 24, ByteArray.empty⟩)
    (peer : Environment (p.scope initial packet.size)) (tick : Nat) :
    ∃ auth trace out, v4Auth 2 (authBytes packet node iv) = some auth ∧
      NativeSchedule p a peer tick s trace out ∧ out.rip = p.wrapper + 732#64 ∧
      FixedAuthReady p initial out packet ∧ authEncoding out.mem initial.regs.rdx auth ∧ emptyRecord out.mem initial.regs.rdx auth ∧
      (∀ x, (p.scope initial packet.size).protected x → ¬(headerSlice initial 40 488).Contains x →
        ¬(childSlot initial).Contains x → out.mem.read x = s.mem.read x) ∧
      trace = handshakeBodyEvents p initial ((authBytes packet node iv).length - 131) := by
  let bytes := authBytes packet node iv
  let id := bytes.take 32
  let sig := (bytes.drop 34).take 64
  let key := (bytes.drop 98).take 33
  let enr := bytes.drop 131
  obtain ⟨idLen, sigLen, keyLen, enrLen⟩ := handshake_field_lengths accepts
  obtain ⟨nodeId, selected, idBytes⟩ := vectorOf_exists idLen
  have lower : 131 ≤ bytes.length := accepts.1
  change enr.length = bytes.length - 131 at enrLen
  have upper : enr.length ≤ 300 := by
    have cap := accepts.2.2.2
    change bytes.length ≤ 431 at cap
    omega
  have length := auth_bytes_length packet node iv passed
  change bytes.length = _ at length
  have recordValue : s.regs.get .rcx = BitVec.ofNat 64 enr.length := by
    change _ = BitVec.ofNat 64 (bytes.drop 131).length
    rw [enrLen, ← ready.count accepts]
    simp
  let prepared := step storeRecordCount s
  obtain ⟨first, stored, firstEvents, start, regs, running, storedMem⟩ :=
    entry.store_record_count (ready.pc.trans (if_pos accepts)) ready.toFixedAuthReady
  obtain ⟨recordMem, recordRun, recordHeld⟩ := entry.schedule_replay stored peer tick
  let startCpu := {prepared with mem := recordMem}
  have startReady : FixedAuthReady p initial startCpu packet :=
    ⟨running, (congrArg (·.2.2.2.2.2) stored.platform).trans ready.direction,
      by change prepared.regs.get .rsp = _; rw [regs, ready.stack],
      by change prepared.regs.get .r12 = _; rw [regs, ready.header],
      by change prepared.regs.get .r15 = _; rw [regs, ready.auth],
      entry.images_frame (entry.replay_images ready.images stored) (fun x h => recordHeld x (.inl h))⟩
  let countRegion := headerSlice initial 216 8
  have countValid : countRegion.Valid := regionSlice_valid _ 216 8 entry.headerPlaced (by change 224 ≤ 1064; decide)
  have countFrames (x : Val) (outside : ¬countRegion.Contains x) :
      prepared.mem.read x = s.mem.read x := by
    rw [storedMem]
    have result := write_word_outside (m := s.mem) countValid 0 (by change 8 ≤ 8; decide)
      (s.regs.get .rcx) x outside
    simpa only [putAt, BitVec.add_zero] using result
  have storeFrame : ProtectedCopyFrame p initial packet s.mem startCpu.mem 216 8 :=
    fun x h off _ => (recordHeld x h).trans (countFrames x off)
  have initialCount : wordAt startCpu.mem initial.regs.rdx 216 = BitVec.ofNat 64 enr.length := by
    have same : wordAt startCpu.mem initial.regs.rdx 216 = wordAt prepared.mem initial.regs.rdx 216 := by
      apply read_word_congr
      intro i hi
      have loc := caller_region_contains_offset countRegion countValid i hi
      exact recordHeld _ (.inr (.inl (regionSlice_inside _ 216 8 entry.headerPlaced
        (by change 224 ≤ 1064; decide) _ loc)))
    rw [same, storedMem, wordAt_putAt_same, recordValue]
  have prefixWords (off : Nat) (beforeCount : off + 8 ≤ 216)
      (fit : off + 8 ≤ 1064) :
      wordAt startCpu.mem initial.regs.rdx off = wordAt s.mem initial.regs.rdx off :=
    entry.header_word_after_copy (by decide) fit (.inl beforeCount) storeFrame
  have originalCap : wordAt s.mem initial.regs.rdx 200 = 324#64 := by
    exact (Crypto.X86_64.byteView_read64 s.mem _).trans record.1
  have originalOff : wordAt s.mem initial.regs.rdx 208 = 24#64 := by
    have h := record.offset
    rw [BitVec.add_assoc] at h
    exact (Crypto.X86_64.byteView_read64 s.mem _).trans h
  have atId : startCpu.rip = p.wrapper + 645#64 := start
  have startPlain := entry.plain_after_copy (by decide) plain storeFrame
  have srcId : Bytes startCpu.mem (plaintextBase initial + BitVec.ofNat 64 23) id := by
    exact auth_slice_from_clear (off := 0) (n := 32) startPlain (by omega)
  let tId := tick + first.length
  obtain ⟨idSetup, ranIdSetup, idSetupEvents⟩ := entry.handshake_copy_args atId startReady.live startReady.images
  obtain ⟨firstLocal, firstChild, firstCopy, idOut, idCaller, idRun, _, idReady, atSig, idStored, idFrame, idLocalEvents, idCopyEvents⟩ :=
    entry.fixed_auth_scheduled .copyHandshakeId rfl (dst := 40) (dw := 5) (src := 0) (sw := 3) (n := 32)
      (fun _ => rfl) (by rw [atId, BitVec.add_assoc]; rfl) startReady (by decide) (by decide) idLen srcId ranIdSetup peer tId
  let tSig := tId + firstLocal.length + firstCopy.length
  have idPlain := entry.plain_after_copy (by decide : 40 + 32 ≤ 1064) startPlain idFrame
  have srcSig : Bytes idOut.mem (plaintextBase initial + BitVec.ofNat 64 (23 + 34)) sig :=
    auth_slice_from_clear idPlain (by omega)
  obtain ⟨sigSetup, ranSigSetup, sigSetupEvents⟩ := entry.signature_copy_args atSig idReady.live idReady.images
  obtain ⟨sigLocal, sigChild, sigCopy, sigOut, sigCaller, sigRun, _, sigReady, atKey, sigStored, sigFrame, sigLocalEvents, sigCopyEvents⟩ :=
    entry.fixed_auth_scheduled .copySignature rfl (dst := 96) (dw := 5) (src := 34) (sw := 4) (n := 64)
      (by decide) (by rw [atSig, BitVec.add_assoc]; rfl) idReady (by decide) (by decide) sigLen srcSig ranSigSetup peer tSig
  let tKey := tSig + sigLocal.length + sigCopy.length
  have sigPlain := entry.plain_after_copy (by decide : 96 + 64 ≤ 1064) idPlain sigFrame
  have srcKey : Bytes sigOut.mem (plaintextBase initial + BitVec.ofNat 64 (23 + 98)) key :=
    auth_slice_from_clear sigPlain (by omega)
  obtain ⟨keySetup, ranKeySetup, keySetupEvents⟩ := entry.key_copy_args atKey sigReady.live sigReady.images
  obtain ⟨keyLocal, keyChild, keyCopy, keyOut, keyCaller, keyRun, _, keyReady, atRecord, keyStored, keyFrame, keyLocalEvents, keyCopyEvents⟩ :=
    entry.fixed_auth_scheduled .copyKey rfl (dst := 160) (dw := 8) (src := 98) (sw := 4) (n := 33)
      (by decide) (by rw [atKey, BitVec.add_assoc]; rfl) sigReady (by decide) (by decide) keyLen srcKey ranKeySetup peer tKey
  let tRecord := tKey + keyLocal.length + keyCopy.length
  have keyPlain := entry.plain_after_copy (by decide : 160 + 33 ≤ 1064) sigPlain keyFrame
  have srcRecord : Bytes keyOut.mem (plaintextBase initial + 154#64) enr := by
    have source := auth_slice_from_clear (off := 131) (n := enr.length) keyPlain (by rw [← length]; omega)
    rw [List.take_of_length_le (Nat.le_refl _)] at source
    exact source
  have stableWords (off : Nat) (first : 193 ≤ off) (inside : off + 8 ≤ 1064) :
      wordAt keyOut.mem initial.regs.rdx off = wordAt startCpu.mem initial.regs.rdx off := by
    rw [entry.header_word_after_copy (by decide) inside (.inr first) keyFrame,
      entry.header_word_after_copy (by decide) inside (.inr (by omega)) sigFrame,
      entry.header_word_after_copy (by decide) inside (.inr (by omega)) idFrame]
  have savedCount : wordAt keyOut.mem initial.regs.rdx 216 = BitVec.ofNat 64 enr.length :=
    (stableWords 216 (by decide) (by decide)).trans initialCount
  obtain ⟨recLocal, recChild, recCopy, out, recCaller, recRun, _, outPC, outReady, recordStored, recordFrame, recLocalEvents, recCopyEvents⟩ :=
    entry.record_copy_scheduled atRecord keyReady savedCount upper srcRecord peer tRecord
  have recordFits : 224 + enr.length ≤ 1064 := by omega
  have countOut : wordAt out.mem initial.regs.rdx 216 = BitVec.ofNat 64 enr.length :=
    (entry.header_word_after_copy recordFits (by decide) (.inl (by decide)) recordFrame).trans savedCount
  have beforeCount (off : Nat) (lo : 193 ≤ off) (hi : off + 8 ≤ 216) :
      wordAt out.mem initial.regs.rdx off = wordAt s.mem initial.regs.rdx off :=
    (entry.header_word_after_copy recordFits (by omega) (.inl (by omega)) recordFrame).trans
      ((stableWords off lo (by omega)).trans (prefixWords off hi (by omega)))
  have cap : wordAt out.mem (initial.regs.rdx + 200#64) 0 = 324#64 := by
    simpa only [wordAt, BitVec.add_zero] using (beforeCount 200 (by decide) (by decide)).trans originalCap
  have offset : wordAt out.mem (initial.regs.rdx + 200#64) 8 = 24#64 := by
    simpa only [wordAt, BitVec.add_assoc] using (beforeCount 208 (by decide) (by decide)).trans originalOff
  have recWidth : wordAt out.mem (initial.regs.rdx + 200#64) 16 = BitVec.ofNat 64 enr.length := by
    simpa only [wordAt, BitVec.add_assoc] using countOut
  have encoded : EncodedByteList (byteView out.mem) (initial.regs.rdx + 200#64) ⟨324, 24, ⟨enr.toArray⟩⟩ :=
    encoded_list_bytes cap offset recWidth (by rw [BitVec.add_assoc]; exact recordStored)
  have idOutBytes : Bytes out.mem (initial.regs.rdx + 40#64) nodeId.toList := by
    rw [idBytes]
    have fit : 40 + id.length ≤ 1064 := by rw [idLen]; decide
    have fromSig := entry.header_bytes_after_copy (by decide) fit (.inl (by rw [idLen]; decide)) sigFrame idStored
    have fromKey := entry.header_bytes_after_copy (by decide) fit (.inl (by rw [idLen]; decide)) keyFrame fromSig
    exact entry.header_bytes_after_copy recordFits fit (.inl (by rw [idLen]; decide)) recordFrame fromKey
  have sigOutBytes : Bytes out.mem (initial.regs.rdx + 96#64) sig := by
    have fit : 96 + sig.length ≤ 1064 := by rw [sigLen]; decide
    have fromKey := entry.header_bytes_after_copy (by decide) fit (.inl (by rw [sigLen])) keyFrame sigStored
    exact entry.header_bytes_after_copy recordFits fit (.inl (by rw [sigLen]; decide)) recordFrame fromKey
  have keyOutBytes : Bytes out.mem (initial.regs.rdx + 160#64) key :=
    entry.header_bytes_after_copy recordFits (by rw [keyLen]; decide) (.inl (by rw [keyLen]; decide)) recordFrame keyStored
  have outside (x : Val) (off dst n : Nat) (offEq : off = dst - 40)
      (left : 40 ≤ dst) (right : dst + n ≤ 528)
      (apart : ¬(headerSlice initial 40 488).Contains x) : ¬(headerSlice initial dst n).Contains x := by
    intro hit
    apply apart
    let r := headerSlice initial 40 488
    have fits : (regionSlice r off n).bytes = n := rfl
    have base : (regionSlice r off n).base = (headerSlice initial dst n).base := by
      change initial.regs.rdx + 40#64 + BitVec.ofNat 64 off = initial.regs.rdx + BitVec.ofNat 64 dst
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 40 + off = dst by omega]
    have eq : regionSlice r off n = headerSlice initial dst n :=
      congrArg₂ Region.mk base fits
    exact regionSlice_inside r off n (regionSlice_valid _ _ _ entry.headerPlaced (by change 528 ≤ 1064; decide))
      (by change off + n ≤ 488; omega) x (eq ▸ hit)
  have fullFrame (x : Val) (guard : (p.scope initial packet.size).protected x)
      (off : ¬(headerSlice initial 40 488).Contains x) (slot : ¬(childSlot initial).Contains x) :
      out.mem.read x = s.mem.read x :=
    (recordFrame x guard (outside x 184 224 enr.length rfl (by decide) (by omega) off) slot).trans
      ((keyFrame x guard (outside x 120 160 33 rfl (by decide) (by decide) off) slot).trans
      ((sigFrame x guard (outside x 56 96 64 rfl (by decide) (by decide) off) slot).trans
      ((idFrame x guard (outside x 0 40 32 rfl (by decide) (by decide) off) slot).trans
      (storeFrame x guard (outside x 176 216 8 rfl (by decide) (by decide) off) slot))))
  have result : v4Auth 2 bytes = some (.handshake nodeId ⟨sig.toArray⟩ ⟨key.toArray⟩ ⟨enr.toArray⟩) := by
    rw [v4_handshake_fields, if_pos accepts, selected]
    rfl
  refine ⟨_, _, out, result, .scalar recordRun
    (.scalar idCaller (.copy idRun (.scalar sigCaller (.copy sigRun
      (.scalar keyCaller (.copy keyRun (.scalar recCaller (.copy recRun (.finish _ _))))))))),
    outPC, outReady, ⟨idOutBytes, ?_, ?_, encoded⟩, trivial, fullFrame, ?_⟩
  · simpa only [List.toList_toArray] using sigOutBytes
  · simpa only [List.toList_toArray] using keyOutBytes
  · simp only [handshakeBodyEvents, firstEvents, idLocalEvents, idSetupEvents, idCopyEvents,
      sigLocalEvents, sigSetupEvents, sigCopyEvents, keyLocalEvents, keySetupEvents, keyCopyEvents,
      recLocalEvents, recCopyEvents, enrLen, List.append_nil, List.append_assoc]
    rfl

end Discv5.PacketDecode.X86_64
