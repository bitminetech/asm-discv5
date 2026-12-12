import ImportedProofs.Discv5PacketDecode.X86_64.HandshakeSuccess

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event byteView)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open EthLibPacket.Networking.Discv5 (Authdata NodeId)
open EthLibPacket.Cryptography.Aes (Block)

theorem headerSlice_contains {initial : Cpu} (valid : (headerRegion initial).Valid)
    {outer inner width count : Nat} (room : outer + width ≤ 1064) (start : outer ≤ inner)
    (finish : inner + count ≤ outer + width) {x : Val} (loc : (headerSlice initial inner count).Contains x) :
    (headerSlice initial outer width).Contains x := by
  let r := headerSlice initial outer width
  have sliced : regionSlice r (inner - outer) count = headerSlice initial inner count := by
    unfold r headerSlice regionSlice
    congr 1
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le]
    omega
  exact regionSlice_inside r (inner - outer) count (regionSlice_valid _ _ _ valid room)
    (by change inner - outer + count ≤ width; omega) x (sliced ▸ loc)

theorem flag_word (flag expected : UInt8) :
    flag.toBitVec.zeroExtend 64 = expected.toBitVec.zeroExtend 64 ↔ flag = expected := by
  constructor
  · intro eq
    apply UInt8.toBitVec_inj.mp
    have low := congrArg (fun x : BitVec 64 => x.setWidth 8) eq
    simpa [BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le] using low
  · rintro rfl
    rfl

structure AuthResult (p : Program) (initial out : Cpu) (packet : ByteList) (value : Option Authdata) : Prop
    extends FixedAuthReady p initial out packet where
  pc : out.rip = p.wrapper + (if value.isSome then 732#64 else 736#64)
  encoding : ∀ auth, value = some auth → authEncoding out.mem initial.regs.rdx auth ∧
    emptyRecord out.mem initial.regs.rdx auth

set_option maxRecDepth 16000 in
theorem Entry.auth_stage {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    (ready : AuthReady p initial s packet node iv)
    (passed : ¬badEnvelope (clearFlag packet node iv) packet.bytes.size (authSize (clearBytes packet node iv)))
    (peer : Environment (p.scope initial packet.size)) (tick : Nat) :
    ∃ trace out, NativeSchedule p a peer tick s trace out ∧
      AuthResult p initial out packet (v4Auth (clearFlag packet node iv) (authBytes packet node iv)) ∧
      ProtectedCopyFrame p initial packet s.mem out.mem 40 488 := by
  let flag := clearFlag packet node iv
  let bytes := authBytes packet node iv
  let n := authSize (clearBytes packet node iv)
  have length : bytes.length = n := auth_bytes_length packet node iv passed
  have countCap : n ≤ 473 := by
    change authSize (clearBytes packet node iv) ≤ 473
    unfold badEnvelope at passed
    omega
  have wordEq (expected : UInt8) (value : Val) (e : expected.toBitVec.zeroExtend 64 = value) :
      flag.toBitVec.zeroExtend 64 = value ↔ flag = expected := e ▸ flag_word flag expected
  have msgIff : flag.toBitVec.zeroExtend 64 = 0#64 ↔ flag = 0 := wordEq 0 0 rfl
  have challengeIff : flag.toBitVec.zeroExtend 64 = 1#64 ↔ flag = 1 := wordEq 1 1 rfl
  have handshakeIff : flag.toBitVec.zeroExtend 64 = 2#64 ↔ flag = 2 := wordEq 2 2 rfl
  have nIff (k : Nat) (fit : k ≤ 473) :
      BitVec.ofNat 64 n = BitVec.ofNat 64 k ↔ n = k := by
    constructor
    · intro h
      have low := congrArg BitVec.toNat h
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)] using low
    · rintro rfl
      rfl
  have failed (target : s.rip = p.wrapper + 736#64) (none : v4Auth flag bytes = none) :
      ∃ trace out, NativeSchedule p a peer tick s trace out ∧
        AuthResult p initial out packet (v4Auth flag bytes) ∧ ProtectedCopyFrame p initial packet s.mem out.mem 40 488 := by
    rw [none]
    exact ⟨[], s, .finish _ _, ⟨ready.toFixedAuthReady, target, fun _ same => by cases same⟩,
      fun _ _ _ _ => rfl⟩
  have inside (off width : Nat) (left : 40 ≤ off) (right : off + width ≤ 528) (x : Val)
      (outside : ¬(headerSlice initial 40 488).Contains x) :
      ¬(headerSlice initial off width).Contains x :=
    fun h => outside (headerSlice_contains entry.headerPlaced (by decide) left right h)
  change ∃ trace out, NativeSchedule p a peer tick s trace out ∧
    AuthResult p initial out packet (v4Auth flag bytes) ∧ ProtectedCopyFrame p initial packet s.mem out.mem 40 488
  by_cases msg : flag = 0
  · by_cases width : n = 32
    · obtain ⟨id, main, called, events, copied, tail, out, ref, first, copy, _, done, pc, outReady, auth, record, frame⟩ :=
        entry.message_auth_success ready passed msg width peer tick
      change v4Auth flag bytes = some (.message id) at ref
      rw [ref]
      refine ⟨_, out, .scalar first (.copy copy (.scalar done (.finish _ _))), ⟨outReady, pc, ?_⟩, ?_⟩
      · intro value eq
        cases eq
        exact ⟨auth, record⟩
      · exact fun x guard off slot => frame x guard (inside 40 32 (by decide) (by decide) x off) slot
    · have sizeBad : BitVec.ofNat 64 n ≠ 32#64 := fun eq => width ((nIff 32 (by decide)).mp eq)
      have target : s.rip = p.wrapper + 736#64 := by
        rw [ready.pc]
        change p.wrapper + authDispatchOffset (flag.toBitVec.zeroExtend 64) (BitVec.ofNat 64 n) = _
        rw [authDispatchOffset, if_pos (msgIff.mpr msg), if_neg sizeBad]
      apply failed target
      rw [msg, v4_message, vectorOf_none (length ▸ width)]
      rfl
  by_cases challenge : flag = 1
  · by_cases width : n = 24
    · obtain ⟨nonce, seq, main, copyChild, copyEvents, copied, loadTrace, loadChild, loadEvents, loaded, tail, out,
        ref, first, copy, _, load, loadRun, _, deliver, pc, outReady, auth, record, frame⟩ :=
        entry.challenge_auth_success ready passed challenge width peer tick
      change v4Auth flag bytes = some (.whoareyou nonce seq) at ref
      rw [ref]
      refine ⟨_, out, .scalar first (.copy copy (.scalar load (.loadBE loadRun (.scalar deliver (.finish _ _))))),
        ⟨outReady, pc, ?_⟩, ?_⟩
      · intro value eq
        cases eq
        exact ⟨auth, record⟩
      · exact fun x guard off slot =>
          frame x guard (inside 72 16 (by decide) (by decide) x off) (inside 88 8 (by decide) (by decide) x off) slot
    · have sizeBad : BitVec.ofNat 64 n ≠ 24#64 := fun eq => width ((nIff 24 (by decide)).mp eq)
      have target : s.rip = p.wrapper + 736#64 := by
        rw [ready.pc]
        change p.wrapper + authDispatchOffset (flag.toBitVec.zeroExtend 64) (BitVec.ofNat 64 n) = _
        rw [authDispatchOffset, if_neg (fun h => msg (msgIff.mp h)), if_pos (challengeIff.mpr challenge), if_neg sizeBad]
      apply failed target
      rw [challenge, v4_challenge, if_neg (length ▸ width)]
  by_cases handshake : flag = 2
  · have target : s.rip = p.wrapper + 594#64 := by
      rw [ready.pc]
      change p.wrapper + authDispatchOffset (flag.toBitVec.zeroExtend 64) (BitVec.ofNat 64 n) = _
      rw [authDispatchOffset, if_neg (fun h => msg (msgIff.mp h)), if_neg (fun h => challenge (challengeIff.mp h)),
        if_pos (handshakeIff.mpr handshake)]
    obtain ⟨guardTrace, serial, guard, checked, mem⟩ := entry.handshake_check_replay ready target passed
    obtain ⟨memory, guardRun, held⟩ := entry.schedule_replay guard peer tick
    let stage := {serial with mem := memory}
    have stageReady : HandshakeChecked p initial stage packet node iv :=
      ⟨⟨checked.live, checked.direction, checked.stack, checked.header, checked.auth,
        entry.images_frame checked.images (fun x h => held x (.inl h))⟩, checked.pc, checked.count⟩
    have stageFrame (x : Val) (access : (p.scope initial packet.size).protected x) :
        memory.read x = s.mem.read x :=
      (held x access).trans (congrArg (fun m : Mem => m.read x) mem)
    by_cases valid : handshakeFits bytes
    · have clear : Bytes stage.mem (plaintextBase initial) (clearBytes packet node iv) :=
        entry.clear_bytes_frame ready.plaintext stageFrame
      have original := encoded_agree (r := headerRegion initial) entry.headerPlaced
        (fun x h => stageFrame x (.inr (.inl h))) 200
        (show (⟨324, 24, ByteArray.empty⟩ : ByteList).WellFormed from ⟨by decide, by decide, by decide, by decide⟩)
        (by change 524 ≤ 1064; decide) ready.record
      obtain ⟨auth, trace, out, result, run, pc, outReady, encoded, empty, final⟩ :=
        entry.handshake_auth_success stageReady valid passed clear original peer (tick + guardTrace.length)
      rw [handshake, result]
      refine ⟨_, out, .scalar guardRun run, ⟨outReady, pc, ?_⟩, ?_⟩
      · intro value eq
        cases eq
        exact ⟨encoded, empty⟩
      · exact fun x h off slot => (final x h off slot).trans (stageFrame x h)
    · rw [handshake, v4_handshake_fields, if_neg valid]
      refine ⟨_, stage, .scalar guardRun (.finish _ _),
        ⟨stageReady.toFixedAuthReady, stageReady.pc.trans (if_neg valid), fun _ h => by cases h⟩, ?_⟩
      exact fun x h _ _ => stageFrame x h
  have target : s.rip = p.wrapper + 736#64 := by
    rw [ready.pc]
    change p.wrapper + authDispatchOffset (flag.toBitVec.zeroExtend 64) (BitVec.ofNat 64 n) = _
    rw [authDispatchOffset, if_neg (fun h => msg (msgIff.mp h)), if_neg (fun h => challenge (challengeIff.mp h)),
      if_neg (fun h => handshake (handshakeIff.mp h))]
  exact failed target (v4_unknown flag bytes ⟨msg, challenge, handshake⟩)

end Discv5.PacketDecode.X86_64
