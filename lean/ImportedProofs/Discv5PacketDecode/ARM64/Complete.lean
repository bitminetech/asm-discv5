import ImportedProofs.Discv5PacketDecode.ARM64.DecodeEnvelope
import ImportedProofs.Discv5PacketDecode.ARM64.RejectSize

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (Region)
open Crypto.AES128CTR.ARM64 (wrapperSuccessBudget ctrFrameLeaveEvents)
open Crypto.HMACSHA256 (stackRegion_valid stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_word read64_eq_of_cells)
open Crypto.Poly1305.ARM64 (decodeAt)
open EthLibPacket.Networking.Discv5 (NodeId Authdata MIN_PACKET_SIZE MAX_PACKET_SIZE mask PROTOCOL_ID)

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000

def decodeBudget (packet : ByteList) : Nat :=
  4940 + 5 * (masked packet.bytes).length + wrapperSuccessBudget (maskInputList packet.bytes).bytes.size

def returnStatus (result : Option Header) : Addr := if result.isSome then 0#64 else 6#64

structure CompletedResult (s t : State) (value : Option Header) : Prop where
  returnPC : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  live : t.status = .Running
  result : t.readReg64 .x0 = returnStatus value
  calleeSaved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  encoded : ∀ header, value = some header → HeaderEncoding t.mem (s.readReg64 .x2) header
  frame : ∀ p, ¬ (headerBuffer s).Contains p → ¬ (stackBuffer s).Contains p → t.mem.cells p = s.mem.cells p

def prepareReturnTrace (base sp : Addr) (value : Option Header) : List InstructionObservation :=
  if value.isSome then [sequential (base + 608#64) sp] else []

def returnTrace (base sp link : Addr) (value : Option Header) : List InstructionObservation :=
  prepareReturnTrace base sp value ++ ctrFrameLeaveEvents (base + 612#64) sp link 1040#12

theorem return_prepared {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {value : Option Header}
    (pc : s.pc = if value.isSome then base + 608#64 else base + 612#64)
    (loaded : (program base calls).CodeLoaded s.mem) (live : s.status = .Running)
    (bad : value = none → s.readReg64 .x0 = 6#64) :
    ∃ t events, LinkedExecution (imageAt base copy ctr loadBE calls) s events t ∧ events.length ≤ 1 ∧
      t.pc = base + 612#64 ∧ t.status = .Running ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      t.readReg64 .x0 = returnStatus value ∧ events = prepareReturnTrace base s.sp value := by
  cases value with
  | none => exact ⟨s, [], .nil _ live, by decide, pc, live, rfl, rfl, bad rfl, rfl⟩
  | some header =>
    let op := moveImmediate .x0 0
    let t := (s.writeReg64 .x0 0#64).advancePC
    have ran := one_step (copy := copy) (ctr := ctr) (loadBE := loadBE) (offset := 608)
      pc (by decide) (show decodeAt (fun addr => program addr calls) 608 = some op by rfl) loaded
      (.localStep (by rfl)) live (show t.status = .Running from live)
    have done : t.pc = base + 612#64 := by
      change s.pc + 4#64 = _
      have atExit : s.pc = base + 608#64 := pc
      rw [atExit, BitVec.add_assoc]
      rfl
    refine ⟨t, _, ran, by change 1 ≤ 1; decide, done, live, rfl, rfl,
      by simp [t, returnStatus, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write], ?_⟩
    change [sequential s.pc s.sp] = [sequential (base + 608#64) s.sp]
    have atSuccess : s.pc = base + 608#64 := pc
    rw [atSuccess]

theorem Entry.finish {base copy ctr loadBE : Addr} {calls : CallWords} {s b : State}
    {packet : ByteList} {nodeId : NodeId} {before : List InstructionObservation} {value : Option Header}
    (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (run : LinkedExecution (imageAt base copy ctr loadBE calls) s before b)
    (pc : b.pc = if value.isSome then base + 608#64 else base + 612#64)
    (live : b.status = .Running) (stack : b.sp = localBase s)
    (status : value = none → b.readReg64 .x0 = 6#64)
    (stable : ∀ p, (saveBuffer s).Contains p → b.mem.cells p = (frameMem s 96#64).cells p)
    (encoded : ∀ header, value = some header → HeaderEncoding b.mem (s.readReg64 .x2) header)
    (frame : ∀ p, ¬(headerBuffer s).Contains p → ¬(stackBuffer s).Contains p → b.mem.cells p = s.mem.cells p) :
    ∃ t events, LinkedExecution (imageAt base copy ctr loadBE calls) b events t ∧
      events.length ≤ 9 ∧ CompletedResult s t value ∧
      events = returnTrace base (localBase s) (s.readReg64 .lr) value := by
  obtain ⟨u, first, prefixRun, len, resume, uLive, uSp, memory, correct, exactPrefix⟩ :=
    return_prepared (copy := copy) (ctr := ctr) (loadBE := loadBE) pc (run.keeps_code entry.wrapperImage) live status
  have top : u.sp + 1040#64 = s.sp - 96#64 := by rw [uSp, stack, localBase]; bv_omega
  have room : 96 ≤ s.sp.toNat := by have := entry.stackAvailable; omega
  have valid : (saveBuffer s).Valid := stackRegion_valid s.sp 96 room
  have spAligned : (restoreBase u).spAligned = true := by
    change (u.sp + 1040#64 &&& 15#64 == 0#64) = true
    rw [top]
    exact beq_iff_eq.mpr (low_mask _ (stackRegion_aligned s.sp 96 entry.stackAligned (by decide) room))
  have readable (i : Fin 12) : u.mem.canRead (u.sp + 1040#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [top]
    exact linked_preserves_read (run.append prefixRun) _ _
      (caller_region_read s.mem (saveBuffer s) valid
        (fun p h => entry.stackAccess.bytes p (save_in_stack s entry.stackAvailable p h)) _ _
        (by have := i.isLt; change 8 * i.val + 8 ≤ 96; omega))
  have saved (i : Fin 12) :
      u.mem.read64 (u.sp + 1040#64 + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
    rw [top, memory]
    have cells : b.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
        (frameMem s 96#64).read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact stable _ (caller_region_contains_offset (saveBuffer s) valid (8 * i.val + j.val)
        (by change 8 * i.val + j.val < 96; have := i.isLt; have := j.isLt; omega))
    rw [cells]
    exact writeWords_word _ _ _ 12 _ i.isLt (by decide)
  have leave := leave_linked (copy := copy) (ctr := ctr) (loadBE := loadBE) resume
    ((run.append prefixRun).keeps_code entry.wrapperImage) uLive spAligned readable
  obtain ⟨endPC, endSP, endMem, endLive, endStatus, _, endSaved⟩ := restored_abi s u (uSp.trans stack) saved
  refine ⟨_, _, prefixRun.append leave, ?_, ⟨endPC, endSP, endLive.trans uLive, endStatus.trans correct, endSaved, ?_, ?_⟩, ?_⟩
  · rw [List.length_append]
    change first.length + 8 ≤ _
    omega
  · rw [endMem, memory]
    exact encoded
  · rw [endMem, memory]
    exact frame
  · have link : u.mem.read64 (u.sp + 1040#64 + 8#64) = s.readReg64 .lr := saved ⟨1, by decide⟩
    rw [exactPrefix, leave_trace u _ spAligned readable link, uSp, stack, resume]
    rfl

def bodyTrace (base copy loadBE : Addr) (s : State) (packetSize : Nat) (clear : List UInt8) :
    List InstructionObservation :=
  if clear.take 6 = PROTOCOL_ID ∧ (clear.drop 6).take 2 ≠ [0, 0] then
    envelopeBodyTrace base copy loadBE s packetSize clear else []

def CompleteTrace (base copy ctr loadBE : Addr) (s : State) (packet : ByteList) (nodeId : NodeId)
    (events : List InstructionObservation) : Prop :=
  if packet.bytes.size < 63 ∨ 1280 < packet.bytes.size then
    events = rejectionTrace base s.sp (s.readReg64 .x0) (s.readReg64 .lr) packet.bytes.size
  else
    ∃ iv masking aesEvents, Authdata.vectorOf 16 (packet.bytes.data.toList.take 16) = some iv ∧
      MaskTrace base copy ctr s packet nodeId iv masking aesEvents ∧
      let clear := mask nodeId iv (masked packet.bytes)
      events = masking ++ staticTrace base (localBase s) clear ++ bodyTrace base copy loadBE s packet.bytes.size clear ++
        returnTrace base (localBase s) (s.readReg64 .lr) (reference nodeId packet.bytes)


theorem Entry.complete {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {packet : ByteList} {nodeId : NodeId} (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (copyPlaced : (⟨copy, 48⟩ : Region).Disjoint (imageRegion base))
    (bePlaced : (⟨loadBE, 32⟩ : Region).Disjoint (imageRegion base)) :
    ∃ t events, LinkedExecution (imageAt base copy ctr loadBE calls) s events t ∧ events.length ≤ decodeBudget packet ∧
      CompletedResult s t (reference nodeId packet.bytes) ∧ CompleteTrace base copy ctr loadBE s packet nodeId events := by
  by_cases malformed : packet.bytes.size < 63 ∨ 1280 < packet.bytes.size
  · have ref : reference nodeId packet.bytes = none := by
      unfold reference
      rw [if_pos (show packet.bytes.size < MIN_PACKET_SIZE ∨ MAX_PACKET_SIZE < packet.bytes.size from malformed)]
    obtain ⟨t, events, run, len, live, reject, returned, stack, _, abi, frame, trace⟩ := size_rejected entry malformed
    refine ⟨t, events, run, by unfold decodeBudget; omega, ?_, ?_⟩
    · rw [ref]
      exact ⟨returned, stack, live, reject, abi, fun _ impossible => by contradiction,
        fun p _ outside => frame p (fun inside => outside (save_in_stack s entry.stackAvailable p inside))⟩
    · rwa [CompleteTrace, if_pos malformed]
  · have size : wellSized packet := by have h := not_or.mp malformed; exact ⟨Nat.le_of_not_gt h.1, Nat.le_of_not_gt h.2⟩
    obtain ⟨u, t, throughStatic, aesEvents, iv, run, steps, ivAnswer, enough, stat, stack, header, total, clearPtr,
      plain, ivBytes, _, frame, saved, masking, maskTrace, staticEvents⟩ := entry.static_header size copyPlaced
    let clear := mask nodeId iv (masked packet.bytes)
    have ref : reference nodeId packet.bytes = decodeClear packet.bytes.size iv clear := by
      unfold reference
      rw [if_neg (show ¬(packet.bytes.size < MIN_PACKET_SIZE ∨ MAX_PACKET_SIZE < packet.bytes.size) from malformed)]
      change (Authdata.vectorOf 16 (packet.bytes.data.toList.take 16)).bind _ = _
      rw [ivAnswer]
      rfl
    have unaffected (p : Addr) (offHdr : ¬(headerBuffer s).Contains p)
        (offStack : ¬(stackBuffer s).Contains p) : t.mem.cells p = s.mem.cells p :=
      (frame p offStack).trans (entry.maskMemory_frame p offHdr offStack)
    by_cases good : clear.take 6 = PROTOCOL_ID ∧ (clear.drop 6).take 2 ≠ [0, 0]
    · have pc : t.pc = base + 236#64 := stat.pc.trans (if_pos good)
      have n : clear.length = min 496 (packet.bytes.size - 16) := (decoded_size nodeId iv packet.bytes size.1).2
      obtain ⟨b, suffix, body, cost, done, restFrame, tailTrace⟩ := entry.after_static copyPlaced bePlaced run
        pc stat.live stack header total size clearPtr plain n ivBytes good.1 good.2
      obtain ⟨out, last, returns, retCost, result, exactReturn⟩ := entry.finish (run.append body) done.pc done.live (done.stack.trans stack)
        done.failure (fun p inside => (restFrame p (fun hit => entry.headerStack p
          ⟨hit, save_in_stack s entry.stackAvailable p inside⟩)).trans (saved p inside))
        done.encoded (fun p h st => (restFrame p h).trans (unaffected p h st))
      refine ⟨out, _, run.append (body.append returns),
        by simp only [List.length_append, decodeBudget]; omega, ref ▸ result, ?_⟩
      rw [CompleteTrace, if_neg malformed]
      refine ⟨iv, masking, aesEvents, ivAnswer, maskTrace, ?_⟩
      dsimp only
      rw [staticEvents, tailTrace, exactReturn, ref, bodyTrace, if_pos good]
      simp only [List.append_assoc, clear]
    · have reject : decodeClear packet.bytes.size iv clear = none := by
        unfold decodeClear
        by_cases protocol : clear.take 6 = PROTOCOL_ID
        · rw [if_neg (not_not_intro protocol), if_pos (Classical.byContradiction (fun h => good ⟨protocol, h⟩))]
        · rw [if_pos protocol]
      have pc : t.pc = base + 612#64 := stat.pc.trans (if_neg good)
      have exit : t.pc = if (none : Option Header).isSome then base + 608#64 else base + 612#64 := pc
      obtain ⟨out, last, returns, retCost, result, exactReturn⟩ := entry.finish run exit stat.live stack
        (fun _ => stat.reject) saved (fun _ impossible => by contradiction) unaffected
      refine ⟨out, _, run.append returns, by simp only [List.length_append, decodeBudget]; omega, ?_, ?_⟩
      · rw [ref, reject]
        exact result
      · rw [CompleteTrace, if_neg malformed]
        refine ⟨iv, masking, aesEvents, ivAnswer, maskTrace, ?_⟩
        dsimp only
        rw [staticEvents, exactReturn, ref, reject, bodyTrace, if_neg good, List.append_nil]

theorem CompleteTrace.public {base copy ctr loadBE : Addr} {s t : State} {packet : ByteList}
    {nodeId : NodeId} {eventsA eventsB : List InstructionObservation}
    (left : CompleteTrace base copy ctr loadBE s packet nodeId eventsA)
    (right : CompleteTrace base copy ctr loadBE t packet nodeId eventsB)
    (same : SameInput s t) : eventsA = eventsB := by
  by_cases malformed : packet.bytes.size < 63 ∨ 1280 < packet.bytes.size
  · simp only [CompleteTrace, if_pos malformed] at left right
    rw [left, right, same.stack, same.packet, same.continuation]
  · simp only [CompleteTrace, if_neg malformed] at left right
    obtain ⟨ivA, maskingA, aesA, decodedA, maskA, traceA⟩ := left
    obtain ⟨ivB, maskingB, aesB, decodedB, maskB, traceB⟩ := right
    have sameIV : ivA = ivB := Option.some.inj (decodedA.symm.trans decodedB)
    have sameMask := maskA.public maskB same
    have localSP : localBase s = localBase t := by simp only [localBase, same.stack]
    have stackRegionBase : (stackBuffer s).base = (stackBuffer t).base := by
      simp only [stackBuffer, Crypto.HMACSHA256.stackRegion, same.stack]
    rw [traceA, traceB, sameIV, sameMask, localSP, same.continuation]
    congr 1
    unfold bodyTrace
    split
    · simp only [envelopeBodyTrace, localSP, stackRegionBase, same.header]
    · rfl

end Discv5.PacketDecode.ARM64
