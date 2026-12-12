import ImportedProofs.Discv5PacketDecode.X86_64.AuthSequence

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event DataByte byteView read64_write64)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLibPacket.Networking.Discv5 (Authdata NodeId)
open EthLibPacket.Cryptography.Aes (Block)

attribute [local irreducible] Mem.readSize Mem.writeSize

def storeSequence : Instr := putWord .r12 88 (.reg .rax) 5

def sequenceDeliverEvents (p : Program) (initial : Cpu) : List Event :=
  [(p.wrapper + 574#64, storeSequence, [⟨true, initial.regs.rdx + 88#64, 8⟩]),
   (p.wrapper + 579#64, jumpForward 148 5, [])]

set_option maxRecDepth 12000 in
theorem Entry.sequence_deliver {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) (pc : s.rip = p.wrapper + 574#64)
    (ready : FixedAuthReady p initial s packet)
    (peer : Environment (p.scope initial packet.size)) (tick : Nat) :
    ∃ trace out, Schedule p.wrapper p.calls a peer tick s trace out ∧
      out.rip = p.wrapper + 732#64 ∧ FixedAuthReady p initial out packet ∧
      out.mem.readSize .q (initial.regs.rdx + 88#64) = s.regs.rax ∧
      (∀ x, (p.scope initial packet.size).protected x → ¬(headerSlice initial 88 8).Contains x →
        out.mem.read x = s.mem.read x) ∧ trace = sequenceDeliverEvents p initial := by
  let stored := step storeSequence s
  have effect := step_putRegister s ready.live .r12 .rax (88#64) 5
  change stored = _ at effect
  have atJump : stored.rip = p.wrapper + 579#64 := by rw [effect, pc, BitVec.add_assoc]; rfl
  have running : stored.ms = none := by rw [effect]; exact ready.live
  have event := entry.replay_at pc (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (show decode archiveTemplate 574 = some storeSequence by decide +kernel)
    ready.live ready.images
    (show Crypto.HMACSHA256.X86_64.localAccesses s storeSequence =
      some [⟨true, s.regs.get .r12 + 88#64, 8⟩] by
      simp [Crypto.HMACSHA256.X86_64.localAccesses, storeSequence, putWord, adr, Crypto.X86_64.dataAccesses,
        Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes])
    (by intro access seen read; obtain rfl := List.mem_singleton.mp seen; cases read)
    (by
      intro access seen _ x hit
      obtain rfl := List.mem_singleton.mp seen
      change DataByte ⟨true, s.regs.get .r12 + 88#64, 8⟩ x at hit
      rw [ready.header] at hit
      exact entry.region_header (offset := 88) (by decide) hit)
  have jump := entry.challenge_done atJump running (entry.replay_images ready.images event)
  have all := event.append jump
  obtain ⟨memory, execution, held⟩ := entry.schedule_replay all peer tick
  have mem : stored.mem = s.mem.writeSize .q (initial.regs.rdx + 88#64) s.regs.rax := by
    rw [effect, ready.header]
    rfl
  have agrees : ∀ x, (headerRegion initial).Contains x → memory.read x = stored.mem.read x :=
    fun x hx => held x (.inr (.inl hx))
  have delivered : memory.readSize .q (initial.regs.rdx + 88#64) = s.regs.rax := by
    have same := region_word_agrees (r := headerRegion initial) entry.headerPlaced agrees 88
      (by change 96 ≤ 1064; decide)
    change memory.readSize .q (initial.regs.rdx + 88#64) = stored.mem.readSize .q (initial.regs.rdx + 88#64) at same
    rw [same, mem, read64_write64]
  have frame (x : Val) (guard : (p.scope initial packet.size).protected x)
      (outside : ¬(headerSlice initial 88 8).Contains x) : memory.read x = s.mem.read x := by
    refine (held x guard).trans ?_
    rw [mem]
    have written := write_word_outside (m := s.mem) (r := headerSlice initial 88 8)
      (regionSlice_valid _ 88 8 entry.headerPlaced (by change 96 ≤ 1064; decide))
      0 (by change 8 ≤ 8; decide) s.regs.rax x outside
    have address : (headerSlice initial 88 8).base + BitVec.ofNat 64 0 = initial.regs.rdx + 88#64 :=
      BitVec.add_zero _
    rwa [address] at written
  refine ⟨_, _, execution, rfl, ⟨running, ?_, ?_, ?_, ?_, ?_⟩, delivered, frame, ?_⟩
  · rw [effect]
    exact ready.direction
  · rw [effect]
    exact ready.stack
  · rw [effect]
    exact ready.header
  · rw [effect]
    exact ready.auth
  · exact entry.images_frame (entry.replay_images ready.images all) (fun x h => held x (.inl h))
  · rw [sequenceDeliverEvents, pc, ready.header]
    rfl

set_option maxRecDepth 14000 in
theorem Entry.challenge_auth_success {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    (ready : AuthReady p initial s packet node iv)
    (passed : ¬badEnvelope (clearFlag packet node iv) packet.bytes.size (authSize (clearBytes packet node iv)))
    (flag : clearFlag packet node iv = 1) (width : authSize (clearBytes packet node iv) = 24)
    (peer : Environment (p.scope initial packet.size)) (tick : Nat) :
    ∃ nonce sequence copyTrace copyChild copyEvents copied loadTrace loadChild loadEvents loaded tail out,
      v4Auth (clearFlag packet node iv) (authBytes packet node iv) = some (.whoareyou nonce sequence) ∧
      Schedule p.wrapper p.calls a peer tick s copyTrace copyChild ∧
      CopySchedule.Scheduled p.copy (p.wrapper + 560#64) peer (tick + copyTrace.length) copyChild copyEvents copied ∧
      copyEvents.length = 20 ∧
      Schedule p.wrapper p.calls a peer (tick + copyTrace.length + copyEvents.length) copied loadTrace loadChild ∧
      LoadBESchedule.Scheduled p.loadBE peer (tick + copyTrace.length + copyEvents.length + loadTrace.length)
        loadChild loadEvents loaded ∧ loadEvents.length = 68 ∧
      Schedule p.wrapper p.calls a peer (tick + copyTrace.length + copyEvents.length + loadTrace.length + loadEvents.length)
        loaded tail out ∧ out.rip = p.wrapper + 732#64 ∧ FixedAuthReady p initial out packet ∧
      authEncoding out.mem initial.regs.rdx (.whoareyou nonce sequence) ∧
      EncodedByteList (byteView out.mem) (initial.regs.rdx + 200#64) ⟨324, 24, ByteArray.empty⟩ ∧
      (∀ x, (p.scope initial packet.size).protected x → ¬(headerSlice initial 72 16).Contains x →
        ¬(headerSlice initial 88 8).Contains x → ¬(childSlot initial).Contains x → out.mem.read x = s.mem.read x) ∧
      copyTrace = authCopyArgEvents p 542 72 5 0 3 16 ++ [callEvent p .copyIdNonce (privateStack initial)] ∧
      copyEvents = authCopyEvents p initial 72 0 16 ∧
      loadTrace = sequenceSetupEvents p initial ∧ loadEvents = sequenceLoadEvents p initial ∧
      tail = sequenceDeliverEvents p initial := by
  let bytes := authBytes packet node iv
  have length : bytes.length = 24 := (auth_bytes_length packet node iv passed).trans width
  have nonceLen : (bytes.take 16).length = 16 := by rw [List.length_take, length]; decide
  obtain ⟨nonce, chosen, nonceBytes⟩ := vectorOf_exists nonceLen
  have seqLen : (bytes.drop 16).length = 8 := by rw [List.length_drop, length]
  let num := UInt64.ofNat (EthLibPacket.Base.ByteOrder.ofBE (bytes.drop 16))
  have firstFlag : ((clearFlag packet node iv).toBitVec.zeroExtend 64) = 1#64 := by rw [flag]; rfl
  have pc : s.rip = p.wrapper + 542#64 := by
    rw [ready.pc, firstFlag, width]
    rfl
  obtain ⟨trace, setup, setupEvents⟩ := entry.challenge_copy_args pc ready.live ready.images
  have nonceSource : Bytes s.mem (plaintextBase initial + BitVec.ofNat 64 (23 + 0)) (bytes.take 16) := by
    dsimp only [bytes, authBytes]
    rw [width, List.take_take]
    exact ready.plaintext.slice 23 16
  obtain ⟨copyTrace, copyChild, copyEvents, copied, copyStart, copyRun, copyTicks, copyReady, callPC, written, frameCopy, exactCopySetup, exactCopy⟩ :=
    entry.fixed_auth_scheduled .copyIdNonce rfl (dst := 72) (dw := 5) (src := 0) (sw := 3) (n := 16)
      (fun _ => rfl) (by rw [pc, BitVec.add_assoc]; rfl) ready.toFixedAuthReady (by decide) (by decide)
      nonceLen nonceSource setup peer tick
  have clear : Bytes copied.mem (plaintextBase initial) (clearBytes packet node iv) := by
    intro i hi
    let loc := plaintextBase initial + BitVec.ofNat 64 i
    have room : i < 496 := by
      rw [clear_bytes_length] at hi
      have bound := Nat.min_le_left 496 (packet.bytes.size - 16)
      omega
    let r := clearSlice initial 0 496
    have rValid : r.Valid := regionSlice_valid _ 1976 496 entry.stack_valid (by change 2472 ≤ 2544; decide)
    have locIn := caller_region_contains_offset r rValid i room
    rw [show r.base = plaintextBase initial from (clear_slice_base initial 0 496).trans (BitVec.add_zero _)] at locIn
    have hs := regionSlice_inside _ 1976 496 entry.stack_valid (by change 2472 ≤ 2544; decide) loc locIn
    have avoids := entry.stack_avoids_header_copy (by decide : 1976 + 496 ≤ 2544)
      (by decide : 1432 ≤ 1976) (by decide : 72 + 16 ≤ 1064) locIn
    exact (frameCopy loc (.inr (.inr hs)) avoids.1 avoids.2).trans (ready.plaintext i hi)
  have seqSource : Bytes copied.mem (plaintextBase initial + 39#64) (bytes.drop 16) := by
    dsimp only [bytes, authBytes]
    rw [width, List.drop_take, List.drop_drop]
    exact clear.slice 39 8
  obtain ⟨loadTrace, loadChild, loadEvents, loaded, loadStart, loadRun, loadTicks, writePC, loadReady, value, frameLoad, exactLoadSetup, exactLoad⟩ :=
    entry.sequence_scheduled callPC copyReady seqLen seqSource peer (tick + copyTrace.length + copyEvents.length)
  obtain ⟨tail, out, delivery, returned, outReady, seqValue, frameDelivery, exactDelivery⟩ :=
    entry.sequence_deliver writePC loadReady peer (tick + copyTrace.length + copyEvents.length + loadTrace.length + loadEvents.length)
  have frameOut (x : Val) (guard : (p.scope initial packet.size).protected x)
      (outsideCopy : ¬(headerSlice initial 72 16).Contains x)
      (outsideStore : ¬(headerSlice initial 88 8).Contains x)
      (outsideSlot : ¬(childSlot initial).Contains x) : out.mem.read x = s.mem.read x :=
    (frameDelivery x guard outsideStore).trans
      ((frameLoad x guard outsideSlot).trans (frameCopy x guard outsideCopy outsideSlot))
  let r := headerSlice initial 72 16
  have rValid : r.Valid := regionSlice_valid _ 72 16 entry.headerPlaced (by change 88 ≤ 1064; decide)
  have nonceOut : Bytes out.mem (initial.regs.rdx + 72#64) nonce.toList := by
    rw [nonceBytes]
    intro i hi
    let x := initial.regs.rdx + 72#64 + BitVec.ofNat 64 i
    have h : r.Contains x :=
      caller_region_contains_offset r rValid i (by change i < 16; rwa [nonceLen] at hi)
    have header := regionSlice_inside _ 72 16 entry.headerPlaced (by change 88 ≤ 1064; decide) x h
    have guard : (p.scope initial packet.size).protected x := .inr (.inl header)
    have offStore : ¬(headerSlice initial 88 8).Contains x :=
      fun hit => regionSlices_disjoint _ 72 16 88 8 entry.headerPlaced (by decide)
        (by change 96 ≤ 1064; decide) x ⟨h, hit⟩
    have offSlot : ¬(childSlot initial).Contains x := fun hit => entry.stackHeader x
      ⟨regionSlice_inside _ 1424 8 entry.stack_valid (by change 1432 ≤ 2544; decide) x hit, header⟩
    exact (frameDelivery x guard offStore).trans ((frameLoad x guard offSlot).trans (written i hi))
  let record := (⟨324, 24, ByteArray.empty⟩ : ByteList)
  have wf : record.WellFormed := ⟨by decide, by decide, by decide, by decide⟩
  have recordOut : EncodedByteList (byteView out.mem) (initial.regs.rdx + 200#64) record := by
    apply ready.record.preserved wf (Nat.le_refl _) (extent := 324)
      (regionSlice_valid _ 200 324 entry.headerPlaced (by change 524 ≤ 1064; decide))
    intro x hx
    have header := regionSlice_inside _ 200 324 entry.headerPlaced (by change 524 ≤ 1064; decide) x hx
    have apart (off n : Nat) (before : off + n ≤ 200) : ¬(headerSlice initial off n).Contains x :=
      fun hit => regionSlices_disjoint _ off n 200 324 entry.headerPlaced before
        (by change 524 ≤ 1064; decide) x ⟨hit, hx⟩
    have offSlot : ¬(childSlot initial).Contains x := fun hit => entry.stackHeader x
      ⟨regionSlice_inside _ 1424 8 entry.stack_valid (by change 1432 ≤ 2544; decide) x hit, header⟩
    change some (none, out.mem.read x) = some (none, s.mem.read x)
    rw [frameOut x (.inr (.inl header)) (apart 72 16 (by decide)) (apart 88 8 (by decide)) offSlot]
  refine ⟨nonce, num, copyTrace, copyChild, copyEvents, copied, loadTrace, loadChild, loadEvents, loaded, tail, out,
    ?_, copyStart, copyRun, copyTicks, loadStart, loadRun, loadTicks, delivery, returned, outReady,
    ⟨nonceOut, seqValue.trans value⟩, recordOut, frameOut,
    exactCopySetup.trans (by rw [setupEvents]), exactCopy, exactLoadSetup, exactLoad, exactDelivery⟩
  rw [flag, v4_challenge, if_pos length, chosen]
  rfl

end Discv5.PacketDecode.X86_64
