import ImportedProofs.Discv5PacketDecode.X86_64.HandshakeGuards

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event)
open EthLibPacket.Networking.Discv5 (NodeId)
open EthLibPacket.Cryptography.Aes (Block)

def reduceRecordCount : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 131), 7⟩

theorem step_reduce_record_count (s : Cpu) (live : s.ms = none) :
    step reduceRecordCount s = {s with
      regs := s.regs.set .rcx (s.regs.get .rcx - 131#64)
      rip := s.rip + 7#64
      flags := Flags.sub .q (s.regs.get .rcx) 131#64 s.flags} := by
  simp [reduceRecordCount, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Flags.subResult]

def handshakeFits (bytes : List UInt8) : Prop :=
  131 ≤ bytes.length ∧ bytes[32]? = some 64 ∧ bytes[33]? = some 33 ∧ bytes.length ≤ 431

instance (bytes : List UInt8) : Decidable (handshakeFits bytes) :=
  inferInstanceAs (Decidable (131 ≤ bytes.length ∧ bytes[32]? = some 64 ∧ bytes[33]? = some 33 ∧ bytes.length ≤ 431))

structure HandshakeChecked (p : Program) (initial out : Cpu) (packet : ByteList)
    (node : NodeId) (iv : Block) : Prop extends FixedAuthReady p initial out packet where
  pc : out.rip = if handshakeFits (authBytes packet node iv) then p.wrapper + 637#64 else p.wrapper + 736#64
  count : handshakeFits (authBytes packet node iv) →
    (out.regs.get .rcx).toNat = (authBytes packet node iv).length - 131

set_option maxRecDepth 10000 in
theorem AuthReady.handshake_octets {p : Program} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (ready : AuthReady p initial s packet node iv)
    (minimum : 131 ≤ (authBytes packet node iv).length) :
    s.mem.read (plaintextBase initial + 55#64) = ((authBytes packet node iv)[32]!).toBitVec ∧
    s.mem.read (plaintextBase initial + 56#64) = ((authBytes packet node iv)[33]!).toBitVec := by
  have payload : Bytes s.mem (plaintextBase initial + BitVec.ofNat 64 23) (authBytes packet node iv) :=
    ready.plaintext.slice 23 (authSize (clearBytes packet node iv))
  rw [getElem!_pos _ 32 (by omega), getElem!_pos _ 33 (by omega)]
  constructor
  · have h := payload 32 (by omega)
    rw [BitVec.add_assoc] at h
    exact h
  · have h := payload 33 (by omega)
    rw [BitVec.add_assoc] at h
    exact h

def handshakeGuardEvents (p : Program) (plain : Val) (bytes : List UInt8) : List Event :=
  handshakeTestEvents p 594 checkHandshakeLength .b 129 6 [] ++
    if bytes.length < 131 then []
    else handshakeTestEvents p 607 (compareAuthOctet 32 64) .ne 122 2 [⟨false, plain + 55#64, 1⟩] ++
      if bytes[32]! ≠ 64 then []
      else handshakeTestEvents p 614 (compareAuthOctet 33 33) .ne 115 2 [⟨false, plain + 56#64, 1⟩] ++
        if bytes[33]! ≠ 33 then []
        else (p.wrapper + 621#64, reduceRecordCount, []) ::
          handshakeTestEvents p 628 checkRecordLength .a 99 2 []

set_option maxRecDepth 14000 in
theorem Entry.handshake_check_replay {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    (ready : AuthReady p initial s packet node iv) (pc : s.rip = p.wrapper + 594#64)
    (passed : ¬badEnvelope (clearFlag packet node iv) packet.bytes.size (authSize (clearBytes packet node iv))) :
    ∃ trace out, Replay p.wrapper p.calls a s trace out ∧ HandshakeChecked p initial out packet node iv ∧
      out.mem = s.mem ∧ trace = handshakeGuardEvents p (plaintextBase initial) (authBytes packet node iv) := by
  let bytes := authBytes packet node iv
  have len := auth_bytes_length packet node iv passed
  have max : (authSize (clearBytes packet node iv)) ≤ 473 := by unfold badEnvelope at passed; omega
  have count : (s.regs.get .rcx).toNat = bytes.length := by
    change _ = (authBytes packet node iv).length
    rw [ready.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact len.symm
  obtain ⟨first, body, lower, firstEvents, next, mem, regs, live⟩ := entry.handshake_minimum pc ready.live ready.images
  rw [count] at next
  have unchangedState {state : Cpu} {trace : List Event}
      (run : Replay p.wrapper p.calls a s trace state) (rs : state.regs = s.regs) (alive : state.ms = none) :
      FixedAuthReady p initial state packet :=
    ⟨alive, (congrArg (·.2.2.2.2.2) run.platform).trans ready.direction,
      by rw [rs, ready.stack], by rw [rs, ready.header], by rw [rs, ready.auth],
      entry.replay_images ready.images run⟩
  have rejectRun {state : Cpu} {trace : List Event}
      (run : Replay p.wrapper p.calls a s trace state) (rs : state.regs = s.regs) (alive : state.ms = none)
      (memSame : state.mem = s.mem) (rejected : ¬handshakeFits bytes) (bad : state.rip = p.wrapper + 736#64)
      (exactTrace : trace = handshakeGuardEvents p (plaintextBase initial) bytes) :
      ∃ trace out, Replay p.wrapper p.calls a s trace out ∧ HandshakeChecked p initial out packet node iv ∧
        out.mem = s.mem ∧ trace = handshakeGuardEvents p (plaintextBase initial) bytes :=
    ⟨trace, state, run, ⟨unchangedState run rs alive, bad.trans (if_neg rejected).symm,
      fun ok => (rejected ok).elim⟩, memSame, exactTrace⟩
  by_cases short : bytes.length < 131
  · exact rejectRun lower regs live mem (fun good => Nat.not_le_of_lt short good.1) (next.trans (if_pos short))
      (by rw [handshakeGuardEvents, if_pos short, List.append_nil, firstEvents])
  have minimum : 131 ≤ bytes.length := by omega
  have atSig : body.rip = p.wrapper + 607#64 := next.trans (if_neg short)
  obtain ⟨sigOctet, keyOctet⟩ := ready.handshake_octets minimum
  have sigSome : bytes[32]? = some bytes[32]! := by
    rw [getElem?_pos _ 32 (by omega), getElem!_pos _ 32 (by omega)]
  have keySome : bytes[33]? = some bytes[33]! := by
    rw [getElem?_pos _ 33 (by omega), getElem!_pos _ 33 (by omega)]
  obtain ⟨sig, afterSig, verifySig, sigEvents, sigPC, sigMem, sigRegs, sigLive⟩ :=
    entry.handshake_signature_width atSig (unchangedState lower regs live)
  have allSig := lower.append verifySig
  rw [mem, sigOctet] at sigPC
  by_cases goodSig : bytes[32]! = 64
  swap
  · have diff : ((authBytes packet node iv)[32]!).toBitVec ≠ 64#8 := fun h => goodSig (UInt8.toBitVec_inj.mp h)
    have bad : ¬handshakeFits bytes := by
      intro h
      exact goodSig (Option.some.inj (sigSome.symm.trans h.2.1))
    exact rejectRun allSig (sigRegs.trans regs) sigLive (sigMem.trans mem) bad (sigPC.trans (if_pos diff))
      (by rw [handshakeGuardEvents, if_neg short, if_pos (show bytes[32]! ≠ 64 from goodSig), List.append_nil, firstEvents, sigEvents])
  have sameSig : ((authBytes packet node iv)[32]!).toBitVec = 64#8 := congrArg UInt8.toBitVec goodSig
  obtain ⟨key, afterKey, verifyKey, keyEvents, keyPC, keyMem, keyRegs, keyLive⟩ :=
    entry.handshake_key_width (sigPC.trans (if_neg (not_not_intro sameSig)))
      (unchangedState allSig (sigRegs.trans regs) sigLive)
  have allKey := allSig.append verifyKey
  rw [sigMem, mem, keyOctet] at keyPC
  by_cases goodKey : bytes[33]! = 33
  swap
  · have diff : ((authBytes packet node iv)[33]!).toBitVec ≠ 33#8 := fun h => goodKey (UInt8.toBitVec_inj.mp h)
    have bad : ¬handshakeFits bytes := by
      intro h
      exact goodKey (Option.some.inj (keySome.symm.trans h.2.2.1))
    exact rejectRun allKey (keyRegs.trans (sigRegs.trans regs)) keyLive
      (keyMem.trans (sigMem.trans mem)) (fun h => bad h) (keyPC.trans (if_pos diff))
      (by rw [handshakeGuardEvents, if_neg short, if_neg (not_not_intro goodSig),
        if_pos (show bytes[33]! ≠ 33 from goodKey), List.append_nil, firstEvents, sigEvents, keyEvents, List.append_assoc])
  have sameKey : ((authBytes packet node iv)[33]!).toBitVec = 33#8 := congrArg UInt8.toBitVec goodKey
  have atSub : afterKey.rip = p.wrapper + 621#64 := keyPC.trans (if_neg (not_not_intro sameKey))
  let reduced := step reduceRecordCount afterKey
  have effect := step_reduce_record_count afterKey keyLive
  change reduced = _ at effect
  have reduce := entry.replay_at atSub (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (show decode archiveTemplate 621 = some reduceRecordCount by decide +kernel)
    keyLive (entry.replay_images ready.images allKey)
    (show Crypto.HMACSHA256.X86_64.localAccesses afterKey reduceRecordCount = some [] from rfl)
    (fun _ absent => by cases absent) (fun _ absent => by cases absent)
  have allSub := allKey.append reduce
  have atCap : reduced.rip = p.wrapper + 628#64 := by rw [effect, atSub, BitVec.add_assoc]; rfl
  have capLive : reduced.ms = none := by rw [effect]; exact keyLive
  have keyRegsAll := keyRegs.trans (sigRegs.trans regs)
  have reducedCount : (reduced.regs.get .rcx).toNat = bytes.length - 131 := by
    rw [effect]
    change ((afterKey.regs.set .rcx (afterKey.regs.get .rcx - 131#64)).get .rcx).toNat = _
    change ((afterKey.regs.get .rcx - 131#64)).toNat = _
    rw [keyRegsAll, BitVec.toNat_sub_of_le]
    · exact congrArg (· - 131) count
    · change 131 ≤ (s.regs.get .rcx).toNat
      rwa [count]
  obtain ⟨cap, out, checked, capEvents, capPC, capMem, capRegs, outLive⟩ :=
    entry.handshake_maximum atCap capLive (entry.replay_images ready.images allSub)
  have all := allSub.append checked
  have nextPC : out.rip = if handshakeFits bytes then p.wrapper + 637#64 else p.wrapper + 736#64 := by
    rw [capPC, reducedCount]
    have fitsIff : handshakeFits bytes ↔ bytes.length ≤ 431 := by
      unfold handshakeFits
      rw [sigSome, keySome, goodSig, goodKey]
      simp [minimum]
    by_cases within : bytes.length ≤ 431
    · rw [if_pos (fitsIff.mpr within), if_neg (by omega)]
    · rw [if_neg (fun h => within (fitsIff.mp h)), if_pos (by omega)]
  have keepRegs (r : GPR) (nonCount : r ≠ .rcx) : out.regs.get r = s.regs.get r := by
    rw [capRegs, effect]
    change (afterKey.regs.set .rcx _).get r = _
    rw [Regs.get_set_ne _ _ _ _ nonCount.symm, keyRegsAll]
  have preserved : FixedAuthReady p initial out packet :=
    ⟨outLive, (congrArg (·.2.2.2.2.2) all.platform).trans ready.direction,
      (keepRegs .rsp (by decide)).trans ready.stack, (keepRegs .r12 (by decide)).trans ready.header,
      (keepRegs .r15 (by decide)).trans ready.auth, entry.replay_images ready.images all⟩
  refine ⟨_, out, all, ⟨preserved, nextPC, fun _ => ?_⟩, ?_, ?_⟩
  · rwa [capRegs]
  · rw [capMem, effect]
    exact keyMem.trans (sigMem.trans mem)
  · change (((first ++ sig) ++ key) ++ [(afterKey.rip, reduceRecordCount, [])]) ++ cap = _
    rw [handshakeGuardEvents, if_neg short, if_neg (not_not_intro goodSig), if_neg (not_not_intro goodKey),
      firstEvents, sigEvents, keyEvents, atSub, capEvents]
    simp only [List.append_assoc, List.singleton_append]

end Discv5.PacketDecode.X86_64
