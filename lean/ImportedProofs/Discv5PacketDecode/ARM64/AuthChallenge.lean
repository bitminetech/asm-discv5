import ImportedProofs.Discv5PacketDecode.ARM64.AuthMessage
import ImportedProofs.Discv5PacketDecode.ARM64.LoadBE

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Baseline (Region CallAccess)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_aligned)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)
open Discv5.Copy.ARM64 (size)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000

private theorem challenge_call_decoded (calls : CallWords) :
    decodeAt (fun addr => program addr calls) 464 = decode calls.copyIdNonce := by
  change decode (calls.copyIdNonce.extractLsb' 24 8 ++ calls.copyIdNonce.extractLsb' 16 8 ++
    calls.copyIdNonce.extractLsb' 8 8 ++ calls.copyIdNonce.extractLsb' 0 8) = decode calls.copyIdNonce
  rw [unpack_word]

private theorem sequence_call_decoded (calls : CallWords) :
    decodeAt (fun addr => program addr calls) 476 = decode calls.loadSequence := by
  change decode (calls.loadSequence.extractLsb' 24 8 ++ calls.loadSequence.extractLsb' 16 8 ++
    calls.loadSequence.extractLsb' 8 8 ++ calls.loadSequence.extractLsb' 0 8) = decode calls.loadSequence
  rw [unpack_word]

def seqOps : List Instr := [addImmediate .x0 .x24 16, moveImmediate .x1 8]
def seqArgs (s : State) : State :=
  ((s.writeReg64 .x0 (s.readReg64 .x24 + 16#64)).writeReg64 .x1 8#64).setPC (s.pc + 8#64)

private theorem seq_checked (calls : CallWords) :
    checkStraightLine (fun addr => program addr calls) 468 seqOps = true := rfl

private theorem seq_effect (s : State) : runDecoded seqOps s = seqArgs s := by
  simp [seqOps, seqArgs, runDecoded, execInstWithSvc, addImmediate, moveImmediate, execAddSubImm, execMoveWide,
    evalAddSub, State.setPC, State.advancePC, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
    RegFile.read, RegFile.write, addWithCarry64_add, BitVec.add_assoc]

private theorem seq_setup_trace (s : State) :
    decodedEvents seqOps s = [sequential s.pc s.sp, sequential (s.pc + 4#64) s.sp] := by
  simp [seqOps, decodedEvents, instructionObservation, sequential, dataAccesses, execInstWithSvc,
    addImmediate, moveImmediate, execAddSubImm, execMoveWide, evalAddSub, State.advancePC,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]

private theorem input_at {m : Memory} {p : Addr} {bytes : List UInt8} (data : Bytes m p bytes) :
    Discv5.LoadBE.ARM64.inputBytes m p bytes.length = bytes := by
  induction bytes generalizing p with
  | nil => rfl
  | cons b bytes ih =>
    simp only [List.length_cons, Discv5.LoadBE.ARM64.inputBytes]
    have first := data 0 (by simp)
    simp only [BitVec.add_zero, List.getElem_cons_zero] at first
    rw [first, UInt8.ofBitVec_toBitVec]
    congr 1
    apply ih
    intro i hi
    change m.read8 (p + BitVec.ofNat 64 1 + BitVec.ofNat 64 i) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    simpa only [Nat.add_comm 1 i, List.getElem_cons_succ] using data (i+1) (by simp; omega)

structure SequenceResult (s t : State) (bytes : List UInt8) : Prop where
  stack : t.sp = s.sp
  header : t.readReg64 .x21 = s.readReg64 .x21
  memory : t.mem = s.mem
  value : t.readReg64 .x0 = (UInt64.ofNat (EthLibPacket.Base.ByteOrder.ofBE bytes)).toBitVec

def sequenceTrace (base sp loadBE input : Addr) : List InstructionObservation :=
  [sequential (base + 468#64) sp, sequential (base + 472#64) sp,
   ⟨base + 476#64, loadBE, sp, sp, []⟩] ++
  loadBEObservations sp (base + 480#64) (Discv5.LoadBE.ARM64.callTrace loadBE (input + 16#64) 8)

theorem Entry.sequence {base copy ctr loadBE : Addr} {calls : CallWords} {s t : State}
    {packet : ByteList} {nodeId : NodeId} {trace : List InstructionObservation} {bytes : List UInt8}
    (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (placed : (⟨loadBE, 32⟩ : Region).Disjoint (imageRegion base))
    (run : LinkedExecution (imageAt base copy ctr loadBE calls) s trace t)
    (pc : t.pc = base + 468#64) (live : t.status = .Running) (stack : t.sp = localBase s)
    (auth : t.readReg64 .x24 = (stackBuffer s).base + 1991#64)
    (len : bytes.length = 8) (payload : Bytes t.mem (t.readReg64 .x24 + 16#64) bytes) :
    ∃ out events, LinkedExecution (imageAt base copy ctr loadBE calls) t events out ∧
      events.length ≤ 47 ∧ out.pc = base + 480#64 ∧ out.status = .Running ∧ SequenceResult t out bytes ∧
      events = sequenceTrace base (localBase s) loadBE ((stackBuffer s).base + 1991#64) := by
  let a := seqArgs t
  let u := called a loadBE
  have code := run.keeps_code entry.wrapperImage
  have args := fragment (copy := copy) (ctr := ctr) (loadBE := loadBE) (seq_checked calls) pc code
    (show (runDecoded seqOps t).status = .Running by rw [seq_effect]; exact live)
  rw [seq_effect] at args
  have callPC : a.pc = base + 476#64 := by change t.pc + 8#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have branch := call_linked (copy := copy) (ctr := ctr) (loadBE := loadBE) callPC (by decide)
    ((sequence_call_decoded calls).trans entry.relocations.loadSequence) (args.keeps_code code) live
  have prefixRun := args.append branch
  have uCode : (Discv5.LoadBE.ARM64.program u.pc).CodeLoaded u.mem := (run.append prefixRun).keeps_code entry.loadBEImage
  have link : u.readReg64 .lr = base + 480#64 := by change a.pc + 4#64 = _; rw [callPC, BitVec.add_assoc]; rfl
  have resume : (program base calls).fetch (u.readReg64 .lr) = some (storeWord .x0 .x21 88#64) :=
    fetch_at (s := u.setPC (u.readReg64 .lr)) (offset := 480) link (by decide) rfl
  have ⟨pcAligned, executable⟩ := actual_fetch (prefixRun.keeps_code code) resume
  have src : u.readReg64 .x0 = t.readReg64 .x24 + 16#64 := rfl
  have srcBase : u.readReg64 .x0 = (stackBuffer s).base + 2007#64 := by rw [src, auth, BitVec.add_assoc]; rfl
  have source := (entry.stackAccess.toReadable.after run).slice 2007 8 (by change 2015 ≤ 2560; decide)
  have alignment : u.sp.toNat % 16 = 0 := by
    change t.sp.toNat % 16 = 0
    rw [stack]
    exact stackRegion_aligned _ 1136 entry.stackAligned (by decide) (by have := entry.stackAvailable; omega)
  have child : Discv5.LoadBE.ARM64.Entry u 8 := by
    refine ⟨⟨live, by decide, rfl, loadBE_image uCode, (span_valid uCode), ?_, ?_, alignment, pcAligned⟩, ?_, executable⟩
    · rw [srcBase]; exact source.valid
    · intro i hi
      rw [srcBase]
      exact source.bytes _ (caller_region_contains_offset (regionSlice (stackBuffer s) 2007 8) source.valid i hi)
    · intro inCode
      apply placed _ ⟨inCode, ?_⟩
      change (imageRegion base).Contains (u.readReg64 .lr)
      rw [link]
      exact caller_region_contains_offset (imageRegion base) (span_valid code) 480 (by change 480 < 644; decide)
  obtain ⟨out, events, loaded, after, running, steps, memory, abi, value, _, loadTrace⟩ :=
    loadBE_call (base := base) (copy := copy) (ctr := ctr) (calls := calls) child uCode
      (permission := scope base copy ctr loadBE s packet.size)
      (fun _ hit => .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl hit))))))))
      (fun p hit => .inr (.inr (regionSlice_inside (stackBuffer s) 2007 8 entry.stackAccess.valid
        (by change 2015 ≤ 2560; decide) p (by rw [srcBase] at hit; exact hit))))
  have childPayload : Discv5.LoadBE.ARM64.payload u 8 = bytes := by
    unfold Discv5.LoadBE.ARM64.payload
    rw [src, ← len]
    exact input_at payload
  have exactValue : out.readReg64 .x0 = (UInt64.ofNat (EthLibPacket.Base.ByteOrder.ofBE bytes)).toBitVec := by
    rw [childPayload, Discv5.LoadBE.reference, EthLib.Base.ByteOrder.ofBE_eq_foldl] at value
    have eq : out.readReg64 .x0 = BitVec.ofNat 64 (out.readReg64 .x0).toNat := by simp
    rw [eq, value, sequence_matches_big_endian]
  have sameStack := congrArg State.sp abi.ambientEq
  have sameHeader : out.readReg64 .x21 = t.readReg64 .x21 := abi.otherRegisters 21 (by decide) (by decide) (by decide) (by decide)
  refine ⟨out, _, prefixRun.append loaded, ?_, after.trans link, running,
    ⟨sameStack, sameHeader, memory, exactValue⟩, ?_⟩
  · simp only [List.length_append]
    change 2 + 1 + events.length ≤ 47
    omega
  · have aStack : a.sp = t.sp := rfl
    have uStack : u.sp = t.sp := rfl
    unfold sequenceTrace
    rw [seq_setup_trace, Discv5.MessageDecrypt.ARM64.branch_trace, loadTrace, callPC, aStack, uStack, stack,
      pc, src, auth, link, BitVec.add_assoc]
    rfl

def authChallengeTrace (base sp copy loadBE input header : Addr) : List InstructionObservation :=
  fixedAuthCopyTrace (base + 452#64) sp copy input (header + 72#64) 16 ++
    sequenceTrace base sp loadBE input ++
    [⟨base + 480#64, base + 484#64, sp, sp, [⟨true, header + 88#64, 8⟩]⟩,
     ⟨base + 484#64, base + 608#64, sp, sp, []⟩]

theorem Entry.auth_challenge {base copy ctr loadBE : Addr} {calls : CallWords} {s t : State}
    {packet : ByteList} {nodeId : NodeId} {trace : List InstructionObservation} {data : List UInt8}
    (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (copyPlaced : (⟨copy, 48⟩ : Region).Disjoint (imageRegion base))
    (bePlaced : (⟨loadBE, 32⟩ : Region).Disjoint (imageRegion base))
    (run : LinkedExecution (imageAt base copy ctr loadBE calls) s trace t)
    (pc : t.pc = base + 452#64) (live : t.status = .Running) (stack : t.sp = localBase s)
    (header : t.readReg64 .x21 = s.readReg64 .x2)
    (source : t.readReg64 .x24 = (stackBuffer s).base + 1991#64) (dataLen : data.length = 24)
    (plain : Bytes t.mem (t.readReg64 .x24) data) :
    ∃ out events, LinkedExecution (imageAt base copy ctr loadBE calls) t events out ∧
      events.length ≤ 137 ∧ out.pc = base + 608#64 ∧ out.status = .Running ∧ out.sp = localBase s ∧
      Bytes out.mem (s.readReg64 .x2 + 72#64) (data.take 16) ∧
      out.mem.read64 (s.readReg64 .x2 + 88#64) = (UInt64.ofNat (EthLibPacket.Base.ByteOrder.ofBE (data.drop 16))).toBitVec ∧
      (∀ p, ¬(regionSlice (headerBuffer s) 72 24).Contains p → out.mem.cells p = t.mem.cells p) ∧
      events = authChallengeTrace base (localBase s) copy loadBE ((stackBuffer s).base + 1991#64) (s.readReg64 .x2) := by
  have nonce : Bytes t.mem (regionSlice (stackBuffer s) 1991 16).base (data.take 16) := by
    intro i hi
    rw [List.getElem_take]
    rw [source] at plain
    exact plain i (by simp only [List.length_take] at hi; omega)
  have nonceLen : (data.take 16).length = 16 := by simp [dataLen]
  have seqLen : (data.drop 16).length = 8 := by simp [dataLen]
  have decoded := (challenge_call_decoded calls).trans entry.relocations.copyIdNonce
  have cont : decodeAt (fun addr => program addr calls) 468 = some (addImmediate .x0 .x24 16) := rfl
  obtain ⟨u, first, copied, copyCost, result, copyTrace⟩ := entry.fixed_auth_copy copyPlaced run pc (by decide) 72 0 16
    (by rfl) decoded cont live stack header source (by decide) (by decide)
  have uPc : u.pc = base + 468#64 := result.returned_from_fixed pc
  have uStack : u.sp = localBase s := by
    have h := congrArg State.sp result.preserved
    exact h.trans stack
  have uHeader : u.readReg64 .x21 = s.readReg64 .x2 := (result.reg 21 (by decide) (by decide)).trans header
  have uSrc : u.readReg64 .x24 = (stackBuffer s).base + 1991#64 := (result.reg 24 (by decide) (by decide)).trans source
  have uNonce : Bytes u.mem (s.readReg64 .x2 + 72#64) (data.take 16) := result.bytes nonce nonceLen.symm
  have stackStable (p : Addr) (inside : (stackBuffer s).Contains p) : u.mem.cells p = t.mem.cells p := by
    apply result.frame
    intro changed
    exact entry.headerStack p ⟨regionSlice_inside (headerBuffer s) 72 16 entry.headerAccess.valid
      (by change 88 ≤ 1064; decide) p changed, inside⟩
  have seqBytes : Bytes u.mem (u.readReg64 .x24 + 16#64) (data.drop 16) := by
    have sourceBytes : Bytes t.mem (t.readReg64 .x24 + 16#64) (data.drop 16) := by
      have takeAll : ((data.drop 16).take 8) = data.drop 16 := by rw [← seqLen, List.take_length]
      simpa only [takeAll] using plain.slice 16 8 (by omega)
    rw [source] at sourceBytes
    rw [uSrc]
    apply sourceBytes.stays
    · intro p inside
      apply stackStable
      rw [BitVec.add_assoc] at inside
      rw [seqLen] at inside
      exact regionSlice_inside (stackBuffer s) 2007 8 entry.stackAccess.valid (by change 2015 ≤ 2560; decide) p inside
    · rw [seqLen, BitVec.add_assoc]
      exact regionSlice_valid (stackBuffer s) 2007 8 entry.stackAccess.valid (by change 2015 ≤ 2560; decide)
  obtain ⟨q, second, parsed, parseCost, storePC, qLive, seq, parsedTrace⟩ := entry.sequence bePlaced (run.append copied)
    uPc result.live uStack uSrc seqLen seqBytes
  have headerQ := seq.header.trans uHeader
  have toStore : q.mem.canWrite (q.readReg64 .x21 + 88#64) 8 = true := by
    rw [headerQ]
    exact linked_preserves_write ((run.append copied).append parsed) _ _
      (caller_region_write _ _ entry.headerAccess.valid entry.headerAccess.writes 88 8 (by change 96 ≤ 1064; decide))
  let w := (q.setMem (q.mem.write64 (q.readReg64 .x21 + 88#64) (q.readReg64 .x0))).advancePC
  have effect : execute (storeWord .x0 .x21 88#64) q = w :=
    store_word_effect q _ _ _ (by decide) toStore
  have store := one_step (copy := copy) (ctr := ctr) (loadBE := loadBE) storePC (by decide)
    (show decodeAt (fun addr => program addr calls) 480 = some (storeWord .x0 .x21 88#64) by rfl)
    ((run.append (copied.append parsed)).keeps_code entry.wrapperImage)
    (.localStep (by rfl)) qLive (by rw [effect]; exact qLive)
  rw [effect] at store
  have jumpPC : w.pc = base + 484#64 := by change q.pc + 4#64 = _; rw [storePC, BitVec.add_assoc]; rfl
  have jump := jump_linked (copy := copy) (ctr := ctr) (loadBE := loadBE) jumpPC (by decide)
    (show decodeAt (fun addr => program addr calls) 484 = some (.b 124#64) by rfl)
    ((run.append (copied.append (parsed.append store))).keeps_code entry.wrapperImage) qLive
  let out := w.setPC (w.pc + 124#64)
  have outPc : out.pc = base + 608#64 := by change w.pc + 124#64 = _; rw [jumpPC, BitVec.add_assoc]; rfl
  have written : out.mem = u.mem.write64 (s.readReg64 .x2 + 88#64)
      (UInt64.ofNat (EthLibPacket.Base.ByteOrder.ofBE (data.drop 16))).toBitVec := by
    change q.mem.write64 (q.readReg64 .x21 + 88#64) (q.readReg64 .x0) = _
    rw [seq.memory, headerQ, seq.value]
  refine ⟨out, _, copied.append (parsed.append (store.append jump)), ?_, outPc, qLive, seq.stack.trans uStack,
    ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append]
    change first.length + (second.length + 2) ≤ 137
    change first.length ≤ 88 at copyCost
    omega
  · intro i inside
    rw [List.length_take, dataLen] at inside
    have safe := outside_slots (s.readReg64 .x2) 72 16 8 88 (.inl (by decide)) (by decide) (by decide) i inside
    let p := s.readReg64 .x2 + 72#64 + BitVec.ofNat 64 i
    have cells : out.mem.cells p = u.mem.cells p := by
      rw [written]
      exact Discv5.Bucket.ARM64.write64_outside _ _ _ _ safe
    change out.mem.read8 p = _
    rw [read8_of_cell p cells]
    exact uNonce i (by rwa [nonceLen])
  · rw [written]
    apply Discv5.Bucket.ARM64.read64_write64
  · intro p outside
    have restrict (off count : Nat) (fit : off + count ≤ 24) :
        ¬Discv5.Copy.ARM64.Within (s.readReg64 .x2 + 72#64 + BitVec.ofNat 64 off) count p := by
      rintro ⟨i, hi, eq⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
      exact outside (within_region (regionSlice_valid (headerBuffer s) 72 24 entry.headerAccess.valid
        (by change 96 ≤ 1064; decide)) ⟨off + i, by change off + i < 24; omega, eq⟩)
    rw [written, Discv5.Bucket.ARM64.write64_outside _ _ _ _ (by
      rw [← show 72#64 + 16#64 = 88#64 by decide, ← BitVec.add_assoc]; exact restrict 16 8 (by decide))]
    exact result.frame p (fun hit => restrict 0 16 (by decide) (by simpa using region_within hit))
  · have qSP := seq.stack.trans uStack
    have wSP : w.sp = localBase s := qSP
    have writeEvent : instructionObservation (storeWord .x0 .x21 88#64) q =
        ⟨base + 480#64, base + 484#64, localBase s, localBase s,
          [⟨true, s.readReg64 .x2 + 88#64, 8⟩]⟩ := by
      unfold instructionObservation
      rw [show execInstWithSvc noSyscalls (storeWord .x0 .x21 88#64) q = w from effect]
      change (⟨q.pc, w.pc, q.sp, w.sp, [⟨true, q.readReg64 .x21 + 88#64, 8⟩]⟩ : InstructionObservation) = _
      rw [storePC, jumpPC, qSP, wSP, headerQ]
    have jumpEvent : instructionObservation (.b 124#64) w =
        ⟨base + 484#64, base + 608#64, localBase s, localBase s, []⟩ := by
      change (⟨w.pc, out.pc, w.sp, w.sp, []⟩ : InstructionObservation) = _
      rw [jumpPC, outPc, wSP]
    simp only [authChallengeTrace, List.append_assoc, copyTrace, parsedTrace, writeEvent, jumpEvent, pc, stack]
    rfl

end Discv5.PacketDecode.ARM64
