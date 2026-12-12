import ImportedProofs.Discv5PacketDecode.ARM64.Authenticate

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside EncodedByteList)
open EthLibPacket.Networking.Discv5 (Authdata NodeId)
open EthLibPacket.Cryptography.Aes (Block)

set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

structure BodyResult (base : Addr) (s t : State) (h : Addr) (value : Option Header) : Prop where
  pc : t.pc = if value.isSome then base + 608#64 else base + 612#64
  live : t.status = .Running
  stack : t.sp = s.sp
  failure : value = none → t.readReg64 .x0 = 6#64
  encoded : ∀ header, value = some header → HeaderEncoding t.mem h header

theorem flag_at {s : State} {clear : List UInt8} (enough : 9 ≤ clear.length)
    (bytes : Bytes s.mem (s.readReg64 .x24) clear) :
    ∃ flag, clear[8]? = some flag ∧ packetFlag s = flag.toBitVec.zeroExtend 64 := by
  exact ⟨clear[8]'(by omega), getElem?_pos _ _ (by omega), by
    unfold packetFlag
    rw [bytes 8 (by omega)]⟩

theorem flag_of_auth {flag : UInt8} {bytes : List UInt8} {auth : Authdata}
    (decoded : v4Auth flag bytes = some auth) : auth.flag = flag := by
  by_cases z : flag = 0
  · rw [z, v4_message] at decoded
    cases tracked : Authdata.vectorOf 32 bytes with
    | none => simp [tracked] at decoded
    | some id =>
      have eq : some (Authdata.message id) = some auth := by simpa [tracked] using decoded
      cases Option.some.inj eq
      exact z.symm
  · by_cases o : flag = 1
    · rw [o, v4_challenge] at decoded
      split at decoded
      · cases tracked : Authdata.vectorOf 16 (bytes.take 16) with
        | none => simp [tracked] at decoded
        | some nonce =>
          have eq : some (.whoareyou nonce (UInt64.ofNat (EthLibPacket.Base.ByteOrder.ofBE (bytes.drop 16)))) = some auth :=
            by simpa [tracked] using decoded
          cases Option.some.inj eq
          exact o.symm
      · contradiction
    · by_cases h : flag = 2
      · by_cases width : bytes.length < 34
        · rw [h, handshake_short bytes width] at decoded; contradiction
        · rw [h, v4_handshake _ _ _ _ (handshake_sizes (Nat.le_of_not_gt width))] at decoded
          split at decoded
          · cases tracked : Authdata.vectorOf 32 (bytes.take 32) with
            | none => simp [tracked] at decoded
            | some id =>
              simp only [tracked, Option.map_some, Option.some.injEq] at decoded
              rw [← decoded]
              exact h.symm
          · contradiction
      · rw [v4_unknown flag bytes ⟨z, o, h⟩] at decoded
        contradiction

theorem header_frame_bytes {a b : Memory} {h : Addr} {bytes : List UInt8} (off : Nat)
    (data : Bytes a (h + BitVec.ofNat 64 off) bytes)
    (delta n : Nat) (distance : off + bytes.length ≤ delta ∨ delta + n ≤ off)
    (boundedData : off + bytes.length ≤ 2^64) (boundedWrites : delta + n ≤ 2^64)
    (frame : ∀ p, ¬(⟨h + BitVec.ofNat 64 delta, n⟩ : Region).Contains p → b.cells p = a.cells p) :
    Bytes b (h + BitVec.ofNat 64 off) bytes := by
  intro i inside
  rw [read8_of_cell _ (frame _ (fun hit =>
    outside_slots h off bytes.length n delta distance boundedData boundedWrites i inside (region_within hit)))]
  exact data i inside

theorem header_frame_word {a b : Memory} {h : Addr} (off delta n : Nat)
    (distance : off + 8 ≤ delta ∨ delta + n ≤ off)
    (boundedWord : off + 8 ≤ 2^64) (boundedWrites : delta + n ≤ 2^64)
    (frame : ∀ p, ¬(⟨h + BitVec.ofNat 64 delta, n⟩ : Region).Contains p → b.cells p = a.cells p) :
    b.read64 (h + BitVec.ofNat 64 off) = a.read64 (h + BitVec.ofNat 64 off) := by
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro i
  exact frame _ (fun hit =>
    outside_slots h off 8 n delta distance boundedWord boundedWrites i.val i.isLt (region_within hit))

def envelopeBodyTrace (base copy loadBE : Addr) (s : State) (packetSize : Nat) (clear : List UInt8) :
    List InstructionObservation :=
  let sp := localBase s
  let masked := sp + 544#64
  let header := s.readReg64 .x2
  let flag := clear[8]?.getD 0
  let n := authSize clear
  flagNonceTrace (base + 236#64) sp masked header ++
  headerCopyTrace (base + 256#64) sp copy (masked + 9#64) (header + 16#64) 12 ++
  (authLengthTrace (base + 260#64) sp masked ++
    envelopeGuardTrace base sp (flag.toBitVec.zeroExtend 64) (BitVec.ofNat 64 packetSize - 39#64) (BitVec.ofNat 64 n)) ++
  (if badEnvelope flag packetSize n then [] else
    associatedTrace base sp copy header ((stackBuffer s).base + 1968#64) n ++
    authenticateTrace base sp copy loadBE (stackBuffer s).base header flag ((clear.drop 23).take n))

theorem Entry.after_static {base copy ctr loadBE : Addr} {calls : CallWords} {s t : State}
    {packet : ByteList} {nodeId : NodeId} {trace : List InstructionObservation} {iv : Block} {clear : List UInt8}
    (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (copyPlaced : (⟨copy, 48⟩ : Region).Disjoint (imageRegion base))
    (bePlaced : (⟨loadBE, 32⟩ : Region).Disjoint (imageRegion base))
    (run : LinkedExecution (imageAt base copy ctr loadBE calls) s trace t)
    (pc : t.pc = base + 236#64) (live : t.status = .Running) (stack : t.sp = localBase s)
    (header : t.readReg64 .x21 = s.readReg64 .x2) (total : t.readReg64 .x23 = BitVec.ofNat 64 packet.bytes.size)
    (size : wellSized packet) (clearPtr : t.readReg64 .x24 = localBase s + 544#64)
    (plain : Bytes t.mem (t.readReg64 .x24) clear)
    (clearLen : clear.length = min 496 (packet.bytes.size - 16))
    (ivBytes : Bytes t.mem (s.readReg64 .x2) iv.toList)
    (protocol : clear.take 6 = EthLibPacket.Networking.Discv5.PROTOCOL_ID)
    (version : (clear.drop 6).take 2 ≠ [0, 0]) :
    ∃ out events, LinkedExecution (imageAt base copy ctr loadBE calls) t events out ∧
      events.length ≤ 4868 ∧ BodyResult base t out (s.readReg64 .x2) (decodeClear packet.bytes.size iv clear) ∧
      (∀ p, ¬(headerBuffer s).Contains p → out.mem.cells p = t.mem.cells p) ∧
      events = envelopeBodyTrace base copy loadBE s packet.bytes.size clear := by
  let h := s.readReg64 .x2
  have hDef : h = s.readReg64 .x2 := rfl
  let n := authSize clear
  have enough : 47 ≤ clear.length := by rw [clearLen]; have := size.1; omega
  have atMost : clear.length ≤ 496 := by rw [clearLen]; exact Nat.min_le_left _ _
  obtain ⟨flag, look, value⟩ := flag_at (by omega) plain
  have nonceLen : ((clear.drop 9).take 12).length = 12 := by rw [List.length_take, List.length_drop]; omega
  obtain ⟨nonce, nonceVector, nonceBytes⟩ := vectorOf_exists (n := 12) nonceLen
  have spec : decodeClear packet.bytes.size iv clear =
      if badEnvelope flag packet.bytes.size n then none
      else (v4Auth flag ((clear.drop 23).take n)).map
        fun auth => ⟨iv, nonce, auth, iv.toList ++ clear.take (23 + n)⟩ :=
    decodeClear_after_static _ _ _ protocol version look nonceVector
  obtain ⟨u, first, copied, firstCost, nextPc, uLive, nonceResult, nonceTrace⟩ := entry.nonce_linked copyPlaced run pc live stack
    header clearPtr enough atMost plain
  have uHeader := nonceResult.header.trans header
  have uStack := nonceResult.stack.trans stack
  have uClear := nonceResult.clearAddress.trans clearPtr
  have uTag := nonceResult.flagValue.trans value
  have uTotal := nonceResult.total.trans total
  have uNonce : Bytes u.mem (h + 16#64) nonce.toList := by rw [nonceBytes, hDef, ← header]; exact nonceResult.nonce
  have uFlag : u.mem.read64 (h + 32#64) = flag.toBitVec.zeroExtend 64 := by rw [hDef, ← header, nonceResult.flagStored, value]
  have clearAddr : u.readReg64 .x24 = (stackBuffer s).base + 1968#64 := by rw [uClear, local_base_eq, BitVec.add_assoc]; rfl
  have throughNonce := run.append copied
  have read (i : Nat) (fit : i < 23) : u.mem.canRead (u.readReg64 .x24 + BitVec.ofNat 64 i) 1 = true := by
    rw [clearAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact linked_preserves_read throughNonce _ _
      (caller_region_read _ _ entry.stackAccess.valid entry.stackAccess.bytes (1968 + i) 1
        (by change 1968 + i + 1 ≤ 2560; omega))
  have nonceFrame (p : Addr) (away : ¬(headerBuffer s).Contains p) : u.mem.cells p = t.mem.cells p := by
    apply nonceResult.frame p
    all_goals rw [header]
    · exact fun hit => away (regionSlice_inside (headerBuffer s) 32 8 entry.headerAccess.valid
        (by change 40 ≤ 1064; decide) p hit)
    · exact fun hit => away (regionSlice_inside (headerBuffer s) 16 12 entry.headerAccess.valid
        (by change 28 ≤ 1064; decide) p hit)
  have nonceIV : Bytes u.mem h iv.toList := by
    have v : iv.toList.length = 16 := Vector.length_toList
    have ivBase : Bytes t.mem (h + 0#64) iv.toList := by simpa using ivBytes
    have putFlag (p : Addr) (off : ¬(⟨h + 32#64, 8⟩ : Region).Contains p)
        (onIv : Discv5.Copy.ARM64.Within h 16 p) : u.mem.cells p = t.mem.cells p := by
      apply nonceResult.frame p (by rwa [header])
      rw [header]
      intro hit
      obtain ⟨i, hi, eq⟩ := onIv
      rw [eq] at hit
      exact outside_slots h 0 16 12 16 (.inl (by decide)) (by decide) (by decide) i hi
        (by simpa using region_within hit)
    intro i inside
    let p := h + BitVec.ofNat 64 i
    have fix : u.mem.cells p = t.mem.cells p := putFlag p (fun hit =>
      outside_slots h 0 16 8 32 (.inl (by decide)) (by decide) (by decide) i
        (by rwa [v] at inside) (by simpa only [BitVec.add_zero] using region_within hit))
      ⟨i, by rwa [v] at inside, rfl⟩
    rw [read8_of_cell p fix]
    exact ivBytes i inside
  obtain ⟨a, second, guards, guardCost, envelope, guardTrace⟩ := auth_envelope_linked (copy := copy) (ctr := ctr) (loadBE := loadBE)
    nextPc (throughNonce.keeps_code entry.wrapperImage) uLive (read 21 (by decide)) (read 22 (by decide)) uTag
    (by have := size.1; omega) (by have := size.2; omega) uTotal (by omega) nonceResult.clearBytes
  have throughGuards := copied.append guards
  have aStack := envelope.stack.trans uStack
  have aHeader := envelope.header.trans uHeader
  have aClear := envelope.clearAddress.trans uClear
  have aPlain : Bytes a.mem (a.readReg64 .x24) clear := by rw [envelope.memory, envelope.clearAddress]; exact nonceResult.clearBytes
  have aIv : Bytes a.mem h iv.toList := by rw [envelope.memory]; exact nonceIV
  have prefixTrace (suffix : List InstructionObservation) :
      (first ++ second) ++ suffix = envelopeBodyTrace base copy loadBE s packet.bytes.size clear ↔
        suffix = if badEnvelope flag packet.bytes.size n then [] else
          associatedTrace base (localBase s) copy h ((stackBuffer s).base + 1968#64) n ++
          authenticateTrace base (localBase s) copy loadBE (stackBuffer s).base h flag ((clear.drop 23).take n) := by
    dsimp only [envelopeBodyTrace]
    rw [look, nonceTrace, guardTrace, stack, clearPtr, header, uClear, uStack]
    exact ⟨List.append_cancel_left, congrArg _⟩
  by_cases invalid : badEnvelope flag packet.bytes.size n
  · rw [if_pos invalid] at spec
    refine ⟨a, _, throughGuards, ?_, ⟨?_, envelope.live, aStack.trans stack.symm, fun _ => envelope.reject, ?_⟩, ?_, ?_⟩
    · rw [List.length_append]; omega
    · rw [spec]; exact envelope.pc.trans (if_pos invalid)
    · intro x eq; rw [spec] at eq; contradiction
    · intro p away; rw [envelope.memory]; exact nonceFrame p away
    · simpa only [List.append_nil] using (prefixTrace []).mpr (if_pos invalid).symm
  · rw [if_neg invalid] at spec
    have cases : (flag ≠ 1 → 87 ≤ packet.bytes.size) ∧ 39 + n ≤ packet.bytes.size ∧ n ≤ 473 := by
      have restrictions := not_or.mp invalid
      have sizes := not_or.mp restrictions.2
      exact ⟨fun different => Nat.le_of_not_gt (fun tooShort => restrictions.1 ⟨different, tooShort⟩),
        Nat.le_of_not_gt sizes.1, Nat.le_of_not_gt sizes.2⟩
    have aPc : a.pc = base + 312#64 := envelope.pc.trans (if_neg invalid)
    have fits : 23 + n ≤ clear.length := by rw [clearLen]; exact authentication_extent _ n cases.2.1 cases.2.2
    let payload := (clear.drop 23).take n
    have payloadLen : payload.length = n := by
      simp only [payload, List.length_take, List.length_drop]; omega
    obtain ⟨b, third, associated, assocCost, bPc, bLive, assoc, assocTrace⟩ := entry.associated_copies copyPlaced
      (run.append throughGuards) aPc envelope.live aStack aHeader aClear (Vector.length_toList) aIv aPlain
      (by rw [envelope.count]; exact cases.2.2) (by rw [envelope.count]; exact fits)
    have bStack := assoc.stack.trans aStack
    have bHeader := assoc.header.trans aHeader
    have bClear := assoc.clearPtr.trans aClear
    have bFlag := assoc.flag.trans envelope.flagValue
    have bNum : (b.readReg64 .x26).toNat = payload.length := by rw [assoc.count, envelope.count, payloadLen]
    have associatedFrame : ∀ p, ¬(⟨h + 528#64, 63 + n⟩ : Region).Contains p → b.mem.cells p = a.mem.cells p := by
      change ∀ p, ¬(⟨h + 528#64, 63 + authSize clear⟩ : Region).Contains p → b.mem.cells p = a.mem.cells p
      rw [hDef, ← aHeader, ← envelope.count]
      exact assoc.frame
    have bPlain : Bytes b.mem (b.readReg64 .x24 + 23#64) payload := by
      rw [assoc.clearPtr]
      apply (aPlain.slice 23 n fits).stays
      · intro p inside
        have addr : a.readReg64 .x24 + 23#64 = (stackBuffer s).base + 1991#64 := by
          rw [aClear, local_base_eq, BitVec.add_assoc, BitVec.add_assoc]
          rfl
        rw [addr, payloadLen] at inside
        have inStack := regionSlice_inside (stackBuffer s) 1991 n entry.stackAccess.valid
          (by change 1991 + n ≤ 2560; omega) p inside
        exact associatedFrame p (fun hit => entry.headerStack p ⟨regionSlice_inside (headerBuffer s)
          528 (63+n) entry.headerAccess.valid (by change 528 + (63+n) ≤ 1064; omega) p hit, inStack⟩)
      · rw [aClear, local_base_eq, BitVec.add_assoc, BitVec.add_assoc, payloadLen]
        exact regionSlice_valid (stackBuffer s) 1991 n entry.stackAccess.valid (by change 1991 + n ≤ 2560; omega)
    have throughAAD := throughGuards.append associated
    obtain ⟨out, last, authenticated, authCost, auth, authTrace⟩ := entry.authenticate copyPlaced bePlaced
      (run.append throughAAD) bPc bLive bStack bHeader bClear bFlag bNum (by rw [payloadLen]; exact cases.2.2) bPlain
    have afterAADHeader (p : Addr) (away : ¬(headerBuffer s).Contains p) : b.mem.cells p = a.mem.cells p :=
      associatedFrame p (fun hit => away (regionSlice_inside (headerBuffer s) 528 (63+n) entry.headerAccess.valid
        (by change 528 + (63+n) ≤ 1064; omega) p hit))
    have mono (p : Addr) (away : ¬(headerBuffer s).Contains p) : out.mem.cells p = t.mem.cells p :=
      (auth.scope p (fun hit => away (regionSlice_inside (headerBuffer s) 40 484 entry.headerAccess.valid
        (by change 524 ≤ 1064; decide) p hit))).trans ((afterAADHeader p away).trans
          ((show a.mem.cells p = u.mem.cells p by rw [envelope.memory]).trans (nonceFrame p away)))
    refine ⟨out, _, throughAAD.append authenticated, ?_, ⟨?_, auth.live, auth.stack.trans (bStack.trans stack.symm),
      ?_, ?_⟩, mono, ?_⟩
    · simp only [List.length_append]
      rw [envelope.count] at assocCost
      omega
    · rw [spec, Option.isSome_map]
      exact auth.pc
    · intro failed
      rw [spec] at failed
      cases dec : v4Auth flag payload
      · exact auth.reject dec
      · rw [dec] at failed; contradiction
    · intro result accepted
      rw [spec] at accepted
      cases enc : v4Auth flag payload with
      | none => rw [enc] at accepted; contradiction
      | some fields =>
        rw [enc] at accepted
        cases Option.some.inj accepted
        obtain ⟨values, emptyRecord⟩ := auth.encode fields enc
        have outIv : Bytes out.mem h iv.toList := by
          have original : Bytes a.mem (h + BitVec.ofNat 64 0) iv.toList := by simpa using aIv
          have kept : Bytes b.mem (h + BitVec.ofNat 64 0) iv.toList :=
            header_frame_bytes 0 original 528 (63+n) (.inl (by rw [Vector.length_toList]; decide))
              (by rw [Vector.length_toList]; decide) (by omega) associatedFrame
          simpa only [BitVec.add_zero] using header_frame_bytes 0 kept 40 484 (.inl (by rw [Vector.length_toList]; decide))
            (by rw [Vector.length_toList]; decide) (by decide) auth.scope
        have outNonce : Bytes out.mem (h + 16#64) nonce.toList := by
          have original : Bytes a.mem (h + 16#64) nonce.toList := by rw [envelope.memory]; exact uNonce
          have kept : Bytes b.mem (h + 16#64) nonce.toList :=
            header_frame_bytes 16 original 528 (63+n) (.inl (by rw [Vector.length_toList]; decide))
              (by rw [Vector.length_toList]; decide) (by omega) associatedFrame
          exact header_frame_bytes 16 kept 40 484 (.inl (by rw [Vector.length_toList]; decide))
            (by rw [Vector.length_toList]; decide) (by decide) auth.scope
        have outFlag : out.mem.read64 (h + 32#64) = fields.flag.toBitVec.zeroExtend 64 := by
          rw [header_frame_word 32 40 484 (.inl (by decide)) (by decide) (by decide) auth.scope,
            header_frame_word 32 528 (63+n) (.inl (by decide)) (by decide) (by omega) associatedFrame,
            envelope.memory, uFlag, flag_of_auth enc]
        have outAssociated : EncodedByteList out.mem (h + 528#64) ⟨536, 24, ⟨(iv.toList ++ clear.take (23+n)).toArray⟩⟩ := by
          have old := assoc.encoded
          rw [aHeader, envelope.count] at old
          refine ⟨?_, ?_, ?_, ?_⟩
          · exact (header_frame_word 528 40 484 (.inr (by decide)) (by decide) (by decide) auth.scope).trans old.1
          · rw [BitVec.add_assoc]
            refine (header_frame_word 536 40 484 (.inr (by decide)) (by decide) (by decide) auth.scope).trans ?_
            simpa only [BitVec.add_assoc] using old.offset
          · rw [BitVec.add_assoc]
            refine (header_frame_word 544 40 484 (.inr (by decide)) (by decide) (by decide) auth.scope).trans ?_
            simpa only [BitVec.add_assoc] using old.count
          · intro i
            have index : i.val < 512 := by
              have z := i.isLt
              change i.val < (iv.toList ++ clear.take (23+n)).toArray.size at z
              rw [List.size_toArray, associated_size _ _ _ fits] at z
              omega
            have pFrame : out.mem.cells (h + 528#64 + BitVec.ofNat 64 (24 + i.val)) =
                b.mem.cells (h + 528#64 + BitVec.ofNat 64 (24 + i.val)) := auth.scope _ (fun hit =>
              outside_slots h 528 536 484 40 (.inr (by decide)) (by decide) (by decide) _ (by omega)
                (region_within hit))
            rw [read8_of_cell _ pFrame]
            exact old.bytes i
        exact ⟨outIv, outNonce, outFlag, values, emptyRecord, outAssociated⟩
    · rw [List.append_assoc ((first ++ second))]
      apply (prefixTrace (third ++ last)).mpr
      rw [if_neg invalid, assocTrace, envelope.count, authTrace]

end Discv5.PacketDecode.ARM64
