import ImportedProofs.Discv5ChallengeNew.ARM64.PublicCallees

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted linear_pc)

set_option maxRecDepth 14000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false

theorem public_of_data {left right : List InstructionObservation}
    (pc : left.map InstructionObservation.pc = right.map InstructionObservation.pc)
    (access : left.map InstructionObservation.accesses = right.map InstructionObservation.accesses) :
    publicTrace left = publicTrace right := by
  suffices footprint : left.map observedAccessEvent = right.map observedAccessEvent by
    simp only [publicTrace, pc, footprint]
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons first left ih =>
    cases right with
    | nil => simp at pc
    | cons second right =>
      simp only [List.map_cons, List.cons.injEq] at pc access ⊢
      exact ⟨by simp only [observedAccessEvent, pc.1, access.1], ih pc.2 access.2⟩

theorem straight_pcs {code : List Instr} {offset : Nat} {s t : State}
    (verified : checkStraightLine program offset code = true) (pc : s.pc = t.pc)
    (a : (runDecoded code s).status = .Running) (b : (runDecoded code t).status = .Running) :
    (decodedEvents code s).map InstructionObservation.pc =
      (decodedEvents code t).map InstructionObservation.pc := by
  induction code generalizing offset s t with
  | nil => rfl
  | cons op tail ih =>
    simp only [checkStraightLine, Bool.and_eq_true, decide_eq_true_eq] at verified
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, sequential⟩, remaining⟩ := verified
    cases tail with
    | nil =>
      simp only [decodedEvents, List.map_cons, List.cons.injEq]
      exact ⟨pc, trivial⟩
    | cons next tail =>
      have rule : Crypto.Poly1305.ARM64.sequential op = true := by simpa using sequential
      have doneA := native_live (next :: tail) (execute op s) (checkStraightLine_permitted remaining) a
      have doneB := native_live (next :: tail) (execute op t) (checkStraightLine_permitted remaining) b
      have nextA := linear_pc op rule s doneA
      have nextB := linear_pc op rule t doneB
      change (execute op s).pc = _ at nextA
      change (execute op t).pc = _ at nextB
      change s.pc :: (decodedEvents (next :: tail) (execute op s)).map InstructionObservation.pc =
        t.pc :: (decodedEvents (next :: tail) (execute op t)).map InstructionObservation.pc
      rw [pc, ih remaining (nextA.trans ((congrArg (· + 4#64) pc).trans nextB.symm)) a b]

theorem straight_public {code : List Instr} {offset : Nat} {s t : State}
    (verified : checkStraightLine program offset code = true) (pc : s.pc = t.pc)
    (a : (runDecoded code s).status = .Running) (b : (runDecoded code t).status = .Running)
    (access : (decodedEvents code s).map InstructionObservation.accesses =
      (decodedEvents code t).map InstructionObservation.accesses) :
    publicTrace (decodedEvents code s) = publicTrace (decodedEvents code t) :=
  public_of_data (straight_pcs verified pc a b) access

theorem endpoint_public {s t v w : State} (same : PublicInputs s t)
    (first : Phase s v 60) (second : Phase t w 60) :
    publicTrace (decodedEvents endpointCode v) = publicTrace (decodedEvents endpointCode w) := by
  apply straight_public (offset := 60) (by decide +kernel)
  · rw [first.pc, second.pc, same.instructionBase]
  · exact (endpoint_arguments _).live.trans first.live
  · exact (endpoint_arguments _).live.trans second.live
  · rfl

theorem protocol_public {s t v w : State} (same : PublicInputs s t)
    (first : Phase s v 104) (second : Phase t w 104) :
    publicTrace (decodedEvents protocolCode v) = publicTrace (decodedEvents protocolCode w) := by
  apply straight_public (offset := 104) (by decide +kernel)
  · rw [first.pc, second.pc, same.instructionBase]
  · exact (protocol_arguments _).live.trans first.live
  · exact (protocol_arguments _).live.trans second.live
  · simp only [protocolCode, protocolSetup, decodedEvents, List.map_cons, List.map_nil,
      instructionObservation, dataAccesses, mov, add, literal]

theorem lookup_public {s t v w : State} (same : PublicInputs s t)
    (first : Phase s v 188) (second : Phase t w 188) :
    publicTrace (decodedEvents lookupCode v) = publicTrace (decodedEvents lookupCode w) := by
  apply straight_public (offset := 188) (by decide +kernel)
  · rw [first.pc, second.pc, same.instructionBase]
  · exact (lookup_arguments _).live.trans first.live
  · exact (lookup_arguments _).live.trans second.live
  · rfl

theorem sequence_public {v w : State} (pc : v.pc = w.pc)
    (left : v.status = .Running) (right : w.status = .Running) :
    publicTrace (decodedEvents sequenceCode v) = publicTrace (decodedEvents sequenceCode w) :=
  straight_public (offset := 208) (by decide +kernel) pc
    ((sequence_arguments _).live.trans left) ((sequence_arguments _).live.trans right) rfl

private theorem first_accesses {v : State}
    (ready : v.mem.canRead (v.readReg64 .x28 + 24#64) 8 = true) :
    (decodedEvents firstDrawCode v).map InstructionObservation.accesses =
      [[⟨false, v.readReg64 .x28 + 24#64, 8⟩], [],
       [⟨true, v.readReg64 .x19 + 64#64, 8⟩], [], [], []] := by
  simp (config := {decide := true}) [State.readReg64, State.readReg, RegFile.read, Reg.x28] at ready
  simp (config := {decide := true}) [firstDrawCode, decodedEvents, instructionObservation,
    dataAccesses, add, mov, literal, execute, execInstWithSvc, execLdr, execAddSubImm,
    State.readReg64, State.readReg, RegFile.read, RegFile.write, State.writeReg, State.writeReg64,
    State.setStatus, State.advancePC, State.setPC, checkRegSPAligned, checkAddrSPAligned, evalAddrMode,
    AddrMode.baseReg, MemWidth.bytes, Reg.x19, Reg.x28, Reg.x9, ready]
  split <;> simp [State.setPState]

theorem first_draw_public {s t v w : State} {sha calls} (same : PublicInputs s t)
    (entryL : Entry s sha calls) (entryR : Entry t sha calls)
    (first : Phase s v 76) (second : Phase t w 76) :
    publicTrace (decodedEvents firstDrawCode v) = publicTrace (decodedEvents firstDrawCode w) := by
  have reads {a b : State} (e : Entry a sha calls) (f : Phase a b 76) :
      b.mem.canRead (b.readReg64 .x28 + 24#64) 8 = true := by
    rw [f.x28]
    exact f.mem.keepsSharedRead e (r := clockBytes a) (by simp [dataRegions]) (by change 8 ≤ 8; decide)
  have writes {a b : State} (e : Entry a sha calls) (f : Phase a b 76) :
      b.mem.canWrite (b.readReg64 .x19 + 64#64) 8 = true := by
    rw [f.x19]
    exact slot_writable e f.mem (off := 64) (len := 8) (by decide)
  have rl := reads entryL first
  have rr := reads entryR second
  apply straight_public (offset := 76) (by decide +kernel)
  · rw [first.pc, second.pc, same.instructionBase]
  · exact (first_draw_arguments _ rl (writes entryL first)).live.trans first.live
  · exact (first_draw_arguments _ rr (writes entryR second)).live.trans second.live
  · rw [first_accesses rl, first_accesses rr, first.x28, second.x28, same.scratchAddress,
      first.x19, second.x19, same.slot]

private theorem nonce_accesses {v : State}
    (w0 : v.mem.canWrite (v.readReg64 .x0) 1 = true)
    (w1 : v.mem.canWrite (v.readReg64 .x0 + 1#64) 1 = true) :
    (decodedEvents nonceCode v).map InstructionObservation.accesses =
      [[], [⟨true, v.readReg64 .x0, 1⟩], [], [⟨true, v.readReg64 .x0 + 1#64, 1⟩],
       [⟨true, v.readReg64 .x0 + 2#64, 1⟩], [], []] := by
  simp (config := {decide := true}) [State.readReg64, State.readReg, RegFile.read] at w0 w1
  simp (config := {decide := true}) [nonceCode, decodedEvents, instructionObservation, dataAccesses,
    strb, add, literal, evalAddrMode, AddrMode.baseReg, MemWidth.bytes, execute,
    execInstWithSvc, execMoveWide, execStr, checkAddrSPAligned, checkRegSPAligned, Memory.writeSized,
    State.readReg64, State.readReg, State.setMem, State.advancePC, State.setPC,
    State.writeReg, State.writeReg64, RegFile.write, RegFile.read, canWrite_write8, w0, w1,
    BitVec.add_assoc, Reg.x9]

private theorem second_accesses {v : State}
    (w0 : v.mem.canWrite (v.readReg64 .x0) 1 = true) :
    (decodedEvents secondDrawCode v).map InstructionObservation.accesses =
      [[], [⟨true, v.readReg64 .x0, 1⟩], [], [⟨true, v.readReg64 .x0 + 1#64, 1⟩],
       [], [], [], []] := by
  simp (config := {decide := true}) [State.readReg64, State.readReg, RegFile.read] at w0
  simp (config := {decide := true}) [secondDrawCode, decodedEvents, instructionObservation, dataAccesses,
    strb, mov, literal, evalAddrMode, AddrMode.baseReg, MemWidth.bytes, execute,
    execInstWithSvc, execMoveWide, execStr, checkAddrSPAligned, checkRegSPAligned, Memory.writeSized,
    State.readReg64, State.readReg, State.setMem, State.advancePC, State.setPC,
    State.writeReg, State.writeReg64, RegFile.write, RegFile.read, canWrite_write8, w0,
    BitVec.add_assoc, Reg.x9]

private theorem header_write {s v : State} {sha calls offset extra}
    (entry : Entry s sha calls) (frame : Frame s v.mem)
    (ptr : v.readReg64 .x0 = challenge s + BitVec.ofNat 64 offset)
    (fits : offset + extra + 1 ≤ 136) :
    v.mem.canWrite (v.readReg64 .x0 + BitVec.ofNat 64 extra) 1 = true := by
  rw [ptr, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact slot_writable entry frame (off := offset + extra) (len := 1) fits

theorem nonce_public {s t v w : State} {sha calls} (same : PublicInputs s t)
    (entryL : Entry s sha calls) (entryR : Entry t sha calls)
    (first : Phase s v 120) (second : Phase t w 120)
    (ptrL : v.readReg64 .x0 = challenge s + 94#64) (ptrR : w.readReg64 .x0 = challenge t + 94#64) :
    publicTrace (decodedEvents nonceCode v) = publicTrace (decodedEvents nonceCode w) := by
  have a0 : v.mem.canWrite (v.readReg64 .x0) 1 = true :=
    by simpa using header_write (offset := 94) (extra := 0) entryL first.mem ptrL (by decide)
  have b0 : w.mem.canWrite (w.readReg64 .x0) 1 = true :=
    by simpa using header_write (offset := 94) (extra := 0) entryR second.mem ptrR (by decide)
  have a1 := header_write (offset := 94) (extra := 1) entryL first.mem ptrL (by decide)
  have a2 := header_write (offset := 94) (extra := 2) entryL first.mem ptrL (by decide)
  have b1 := header_write (offset := 94) (extra := 1) entryR second.mem ptrR (by decide)
  have b2 := header_write (offset := 94) (extra := 2) entryR second.mem ptrR (by decide)
  apply straight_public (offset := 120) (by decide +kernel)
  · rw [first.pc, second.pc, same.instructionBase]
  · exact (nonce_arguments _ a0 a1 a2).live.trans first.live
  · exact (nonce_arguments _ b0 b1 b2).live.trans second.live
  · rw [nonce_accesses a0 a1, nonce_accesses b0 b1, ptrL, ptrR, same.slot]

theorem second_draw_public {s t v w : State} {sha calls} (same : PublicInputs s t)
    (entryL : Entry s sha calls) (entryR : Entry t sha calls)
    (first : Phase s v 152) (second : Phase t w 152)
    (ptrL : v.readReg64 .x0 = challenge s + 109#64) (ptrR : w.readReg64 .x0 = challenge t + 109#64) :
    publicTrace (decodedEvents secondDrawCode v) = publicTrace (decodedEvents secondDrawCode w) := by
  have a0 : v.mem.canWrite (v.readReg64 .x0) 1 = true :=
    by simpa using header_write (offset := 109) (extra := 0) entryL first.mem ptrL (by decide)
  have b0 : w.mem.canWrite (w.readReg64 .x0) 1 = true :=
    by simpa using header_write (offset := 109) (extra := 0) entryR second.mem ptrR (by decide)
  have a1 := header_write (offset := 109) (extra := 1) entryL first.mem ptrL (by decide)
  have b1 := header_write (offset := 109) (extra := 1) entryR second.mem ptrR (by decide)
  apply straight_public (offset := 152) (by decide +kernel)
  · rw [first.pc, second.pc, same.instructionBase]
  · exact (second_draw_arguments _ a0 a1).1.live.trans first.live
  · exact (second_draw_arguments _ b0 b1).1.live.trans second.live
  · rw [second_accesses a0, second_accesses b0, ptrL, ptrR, same.slot]

theorem choice_public {s t v w : State} (same : PublicInputs s t)
    (pc : v.pc = w.pc) (reg : v.readReg64 .x0 = w.readReg64 .x0) :
    publicTrace (decodedEvents (lookupChoice s) v) = publicTrace (decodedEvents (lookupChoice t) w) := by
  cases matchAt : matchedSlot s
  · simp only [lookupChoice, ← same.matchIndex, matchAt, Option.isSome_none, Bool.false_eq_true, if_false]
    apply public_of_data
    · simpa only [decodedEvents, List.map_cons, List.map_nil, List.cons.injEq, and_true] using pc
    · rfl
  · simp only [lookupChoice, ← same.matchIndex, matchAt, Option.isSome_some, if_true]
    have evalV := lookup_choice v
    have evalW := lookup_choice w
    apply public_of_data
    · simp only [decodedEvents, List.map_cons, List.map_nil, List.cons.injEq, and_true,
        instructionObservation]
      change v.pc = w.pc ∧ (runDecoded [lookupChoiceCode] v).pc = (runDecoded [lookupChoiceCode] w).pc
      rw [evalV, evalW, reg, pc]
      simp [State.setPC]
    · change [[], dataAccesses lookupLoadCode (runDecoded [lookupChoiceCode] v)] =
        [[], dataAccesses lookupLoadCode (runDecoded [lookupChoiceCode] w)]
      rw [evalV, evalW]
      simp only [dataAccesses, lookupLoadCode, evalAddrMode, List.cons.injEq, and_true,
        DataAccess.mk.injEq, true_and, add_left_inj]
      exact congrArg (· + 112#64) reg

private def accessPair (write : Bool) (base : Word) (off : Word) : List DataAccess :=
  [⟨write, base + off, 8⟩, ⟨write, base + off + 8#64, 8⟩]

private theorem save_accesses {s : State} {sha calls} (entry : Entry s sha calls) :
    (decodedEvents (Discv5.Reseed.ARM64.saveCode 96#64) s).map InstructionObservation.accesses =
      [accessPair true (s.sp - 96#64) 0#64, [], accessPair true (s.sp - 96#64) 16#64,
       accessPair true (s.sp - 96#64) 32#64, accessPair true (s.sp - 96#64) 48#64,
       accessPair true (s.sp - 96#64) 64#64, accessPair true (s.sp - 96#64) 80#64] := by
  simp only [Discv5.Reseed.ARM64.saveCode, decodedEvents, List.map_cons, List.map_nil,
    instructionObservation, dataAccesses, evalAddrMode, MemWidth.bytes, State.readReg64,
    State.readReg, accessPair, Bool.false_eq_true, if_false,
    stp_offset_kept, add_frame_kept, save_first_stack entry, BitVec.add_zero,
    show s.sp + (-96#64) = s.sp - 96#64 by bv_omega]

private theorem setup_arguments_accesses (s : State) :
    (decodedEvents setupArguments (Discv5.Reseed.ARM64.enteredState s 96#64)).map
      InstructionObservation.accesses =
      [[], [], [⟨false, rootAddress s, 8⟩], [], [], [], []] := by
  simp (config := {decide := true}) [setupArguments, decodedEvents, instructionObservation,
    dataAccesses, mov, add, literal, rootAddress, scratch, execute, execInstWithSvc,
    execLogicalShift, evalLogical, shiftVal, shift64, evalAddrMode, MemWidth.bytes,
    State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.setPC,
    State.advancePC, State.setMem, RegFile.read, RegFile.write,
    Discv5.Reseed.ARM64.enteredState, Reg.x19, Reg.x28, Reg.x29]

theorem setup_public {s t : State} {sha calls} (same : PublicInputs s t)
    (entryL : Entry s sha calls) (entryR : Entry t sha calls) :
    publicTrace (decodedEvents setupCode s) = publicTrace (decodedEvents setupCode t) := by
  apply straight_public setup_verify same.instructionBase (setup_effect entryL).live (setup_effect entryR).live
  simp only [setup_prefix, decodedEvents_append, List.map_append, entered_run entryL, entered_run entryR,
    save_accesses entryL, save_accesses entryR, setup_arguments_accesses, same.stack,
    rootAddress, same.scratchAddress]

private theorem leave_accesses (v : State) :
    (decodedEvents leaveCode v).map InstructionObservation.accesses =
      [accessPair false v.sp 80#64, accessPair false v.sp 64#64, accessPair false v.sp 48#64,
       accessPair false v.sp 32#64, accessPair false v.sp 16#64, accessPair false v.sp 0#64, []] := by
  simp only [leaveCode, decodedEvents, List.map_cons, List.map_nil, instructionObservation,
    dataAccesses, evalAddrMode, MemWidth.bytes, Bool.false_eq_true, if_false, State.readReg64,
    State.readReg, accessPair, BitVec.add_zero, Reg.x27, Reg.x28, Reg.x25, Reg.x26,
    Reg.x23, Reg.x24, Reg.x21, Reg.x22, Reg.x19, Reg.x20, load_stack_kept]
  rfl

theorem leave_public {v w : State} (pc : v.pc = w.pc) (stack : v.sp = w.sp)
    (liveL : (runDecoded leaveCode v).status = .Running)
    (liveR : (runDecoded leaveCode w).status = .Running) :
    publicTrace (decodedEvents leaveCode v) = publicTrace (decodedEvents leaveCode w) := by
  apply straight_public (offset := 224) (by decide +kernel) pc liveL liveR
  rw [leave_accesses, leave_accesses, stack]

end Discv5.ChallengeNew.ARM64
