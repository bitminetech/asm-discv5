import ImportedProofs.Discv5ChallengeNew.ARM64.Suffix

namespace Discv5.ChallengeNew.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Discv5.Reseed.ARM64 (frameMem writeWords_word writeWords_canRead read64_eq_of_cells)

set_option maxRecDepth 14000
set_option maxHeartbeats 4400000

def SaveIntact (s : State) (m : Memory) : Prop :=
  ∀ p, (frameLoan s).Contains p → m.cells p = (frameMem s 96#64).cells p

theorem local_stack_valid {s : State} {sha calls} (entry : Entry s sha calls) : (frameLoan s).Valid :=
  Crypto.HMACSHA256.stackRegion_valid s.sp 96 (by have := entry.frameAvailable; omega)

theorem stack_slice_below_frame {s : State} {sha calls} (entry : Entry s sha calls)
    {offset length : Nat} (fit : offset + length ≤ 608) {p : Word}
    (near : (frameLoan s).Contains p) :
    ¬(regionSlice (stackBytes s) offset length).Contains p := by
  have enough := entry.frameAvailable
  have stackAddr := Discv5.Reseed.ARM64.stack_address s 704 enough
  have frameAddr := Discv5.Reseed.ARM64.stack_address s 96 (by omega)
  change (s.sp - 96#64).toNat ≤ p.toNat ∧ _ at near
  rw [frameAddr] at near
  intro inside
  change (s.sp - 704#64 + BitVec.ofNat 64 offset).toNat ≤ p.toNat ∧
    p.toNat < (s.sp - 704#64 + BitVec.ofNat 64 offset).toNat + length at inside
  have nearTop : (s.sp - 704#64).toNat + offset < 2^64 := by
    rw [stackAddr]
    have := s.sp.isLt
    omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64),
    Nat.mod_eq_of_lt nearTop, stackAddr] at inside
  omega

theorem frame_slot_apart {s : State} {sha calls} (entry : Entry s sha calls)
    {off n : Nat} (fit : off + n ≤ 136) {p : Word} (near : (frameLoan s).Contains p) :
    ¬(regionSlice (slotLoan s) off n).Contains p := fun hit =>
  entry.stackSlot p ⟨frame_inside entry near, regionSlice_inside (slotLoan s) off n entry.slotValid fit p hit⟩

theorem SaveIntact.advance {s : State} {a b : Memory} (kept : SaveIntact s a)
    (same : ∀ p, (frameLoan s).Contains p → b.cells p = a.cells p) :
    SaveIntact s b :=
  fun p near => (same p near).trans (kept p near)

theorem SaveIntact.slot_bytes {s : State} {a : Memory} {sha calls off} (entry : Entry s sha calls)
    (kept : SaveIntact s a) (bytes : List Byte) (fit : off + bytes.length ≤ 136) :
    SaveIntact s (a.writeBytes (challenge s + BitVec.ofNat 64 off) bytes) := by
  apply kept.advance
  intro p near
  apply Copy.ARM64.writeBytes_outside
  exact fun within => frame_slot_apart entry fit near
    (within_region (regionSlice_valid (slotLoan s) off bytes.length entry.slotValid fit) within)

theorem SaveIntact.draw {s : State} {sha calls off} {a b : Memory} (entry : Entry s sha calls)
    (kept : SaveIntact s a) (fit : off + 16 ≤ 136)
    (outside : ∀ p, ¬(childStack s).Contains p → ¬(counterBytes s).Contains p →
      ¬(regionSlice (slotLoan s) off 16).Contains p → b.cells p = a.cells p) : SaveIntact s b :=
  kept.advance fun p near => outside p (stack_slice_below_frame entry (by decide) near)
    (fun here => entry.stackCounter p ⟨frame_inside entry near, here⟩) (frame_slot_apart entry fit near)

theorem SaveIntact.readable {s : State} {m : Memory} {sha calls}
    (entry : Entry s sha calls) (kept : SaveIntact s m) (i : Fin 12) :
    m.canRead ((frameLoan s).base + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [canRead_cells_eq m (frameMem s 96#64) _ _]
  · apply writeWords_canRead
    apply caller_region_read s.mem (frameLoan s) (local_stack_valid entry)
      (fun p near => entry.reads p ⟨stackBytes s, by simp, frame_inside entry near⟩) (8*i.val) 8
    change 8*i.val+8≤96
    have := i.isLt
    omega
  · intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact kept _ (caller_region_contains_offset _ (local_stack_valid entry) (8*i.val+j) (by
      change 8*i.val+j<96
      have := i.isLt
      omega))

theorem SaveIntact.word {s : State} {m : Memory} {sha calls}
    (entry : Entry s sha calls) (kept : SaveIntact s m) (i : Fin 12) :
    m.read64 ((frameLoan s).base + BitVec.ofNat 64 (8*i.val)) =
      s.readReg64 (Discv5.Reseed.ARM64.savedRegister i.val) := by
  have exactWord : (frameMem s 96#64).read64 ((frameLoan s).base + BitVec.ofNat 64 (8*i.val)) =
      s.readReg64 (Discv5.Reseed.ARM64.savedRegister i.val) := by
    apply writeWords_word
    · exact i.isLt
    · decide
  apply Eq.trans _ exactWord
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact kept _ (caller_region_contains_offset _ (local_stack_valid entry) (8*i.val+j.val) (by
    change 8*i.val+j.val<96
    have := i.isLt
    have := j.isLt
    omega))

theorem restore_saved_registers {s v : State} {sha calls} (entry : Entry s sha calls)
    (saved : SaveIntact s v.mem) (stack : v.sp = s.sp - 96#64) (pc : Word) (i : Fin 12) :
    ((Discv5.Reseed.ARM64.restoreState v 96#64).setPC pc).readReg64
        (Discv5.Reseed.ARM64.savedRegister i.val) =
      s.readReg64 (Discv5.Reseed.ARM64.savedRegister i.val) := by
  have word := saved.word entry i
  rcases i with ⟨i, bound⟩
  interval_cases i
  all_goals
    change v.mem.read64 (v.sp + _) = _
    rw [stack]
    exact word

/-- The two random calls use separate native entry states. The intermediate
memory equations retain the exact order of the local stores and child calls. -/
structure CallStages (s t : State) (events : List InstructionObservation) : Prop where
  path : Replay s.pc s events t
  ip : t.pc = s.readReg64 .lr
  running : t.status = .Running
  stack : t.sp = s.sp
  abi : ModeledCPUABI s t
  frame : Frame s t.mem
  restored : ∀ i : Fin 12, t.readReg64 (Discv5.Reseed.ARM64.savedRegister i.val) =
    s.readReg64 (Discv5.Reseed.ARM64.savedRegister i.val)
  transfers : ∃ a b c d e f g h : State,
    a.mem = (frameMem s 96#64).writeBytes (challenge s)
      (Copy.ARM64.readBytes (frameMem s 96#64) (senderAddress s) 32) ∧
    b.mem = a.mem.writeBytes (challenge s + 32#64) (Copy.ARM64.readBytes a.mem (endpointAddress s) 32) ∧
    (runDecoded firstDrawCode b).mem = b.mem.write64 (sentAddress s) ((input s).clock + 1#64) ∧
    DrawResult s (runDecoded firstDrawCode b).mem c.mem 72 ∧
    (∀ p, ¬(childStack s).Contains p → ¬(counterBytes s).Contains p →
      ¬(regionSlice (slotLoan s) 72 16).Contains p → c.mem.cells p = (runDecoded firstDrawCode b).mem.cells p) ∧
    d.mem = c.mem.writeBytes (challenge s + 88#64) (Copy.ARM64.readBytes c.mem (protocolAddress s.pc) 6) ∧
    e.mem = (d.mem.writeBytes (challenge s + 94#64) [0, 1, 1]).writeBytes (challenge s + 97#64)
      (Copy.ARM64.readBytes (d.mem.writeBytes (challenge s + 94#64) [0, 1, 1]) (nonceAddress s) 12) ∧
    (runDecoded secondDrawCode e).mem = e.mem.writeBytes (challenge s + 109#64) [0, 24] ∧
    DrawResult s (runDecoded secondDrawCode e).mem f.mem 111 ∧
    (∀ p, ¬(childStack s).Contains p → ¬(counterBytes s).Contains p →
      ¬(regionSlice (slotLoan s) 111 16).Contains p → f.mem.cells p = (runDecoded secondDrawCode e).mem.cells p) ∧
    (∀ p, ¬(findStack s).Contains p → g.mem.cells p = f.mem.cells p) ∧
    (∀ p, ¬(sequenceLoan s).Contains p → h.mem.cells p = g.mem.cells p) ∧
    h.mem.readBytes (sequenceLoan s).base 8 = StoreBE.encode (knownSequence (input s)) 8 ∧ t.mem = h.mem ∧
    Frame s a.mem ∧ Frame s c.mem ∧ Frame s d.mem

structure ObservationStages (s : State) (sha : Word) (calls : Random.ARM64.BranchWords)
    (events : List InstructionObservation) : Prop where
  pieces : ∃ (a b c d e f g h : State) (p0 p1 p2 p3 p4 p5 p6 p7 : List InstructionObservation),
    Phase s a 60 ∧ Phase s b 76 ∧ Phase s c 104 ∧ Phase s d 120 ∧
    Phase s e 152 ∧ Phase s f 188 ∧
    g.pc = site s.pc 200 ∧ g.status = .Running ∧ Frame s g.mem ∧
    g.readReg64 .x0 = ((matchedSlot s).map (nodeAddress s)).getD 0#64 ∧
    h.pc = site s.pc 224 ∧ h.sp = s.sp - 96#64 ∧ (runDecoded leaveCode h).status = .Running ∧
    d.readReg64 .x0 = challenge s + 94#64 ∧ e.readReg64 .x0 = challenge s + 109#64 ∧
    CopyObservation s (runDecoded setupCode s) (senderBytes s) 0 56 (-0x26d8#64) p0 ∧
    CopyObservation s (runDecoded endpointCode a) (endpointBytes s) 32 72 (-0x26e8#64) p1 ∧
    RandomObservation s (runDecoded firstDrawCode b) sha calls 72 100 (-0x2434#64) p2 ∧
    CopyObservation s (runDecoded protocolCode c) (protocolBytes s.pc) 88 116 (-0x2714#64) p3 ∧
    CopyObservation s (runDecoded nonceCode d) (nonceBytes s) 97 148 (-0x2734#64) p4 ∧
    RandomObservation s (runDecoded secondDrawCode e) sha calls 111 184 (-0x2488#64) p5 ∧
    FindObservation s (runDecoded lookupCode f) p6 ∧
    StoreObservation s (runDecoded sequenceCode (runDecoded (lookupChoice s) g)) p7 ∧
    events = decodedEvents setupCode s ++ p0 ++
      (decodedEvents endpointCode a ++ p1 ++
      (decodedEvents firstDrawCode b ++ p2 ++
      (decodedEvents protocolCode c ++ p3 ++
      (decodedEvents nonceCode d ++ p4 ++
      (decodedEvents secondDrawCode e ++ p5 ++
      (decodedEvents lookupCode f ++ p6 ++
      (decodedEvents (lookupChoice s) g ++
        (decodedEvents sequenceCode (runDecoded (lookupChoice s) g) ++ p7) ++
        decodedEvents leaveCode h)))))))

theorem serial_observed_stages {s : State} {sha calls} (entry : Entry s sha calls) :
    ∃ t trace, CallStages s t trace ∧ TraceVerified s sha trace ∧ ObservationStages s sha calls trace := by
  obtain ⟨a, p0, r0, aReady, am, g0, wg0⟩ := initial_sender entry
  obtain ⟨b, p1, r1, bReady, bm, g1, wg1⟩ := endpoint_advance entry aReady
  obtain ⟨c, p2, r2, cReady, cm, iv, keepC, g2, wg2⟩ := iv_advance entry bReady
  obtain ⟨d, p3, r3, dReady, dm, pointerD, g3, wg3⟩ := protocol_advance entry cReady
  obtain ⟨e, p4, r4, eReady, em, pointerE, g4, wg4⟩ := nonce_advance entry dReady pointerD
  obtain ⟨f, p5, r5, fReady, fm, nonce, keepF, pointerF, g5, wg5⟩ := id_nonce_advance entry eReady pointerE
  obtain ⟨g, p6, r6, gip, glive, gsp, gframe, found, pointerG, keepG, g6, ambientG, wg6⟩ := lookup_advance entry fReady pointerF
  obtain ⟨h, p7, r7, hip, hlive, hsp, hframe, seq, keepH, g7, ambientH, wg7⟩ :=
    sequence_advance entry gframe gip glive gsp found pointerG
  have original : SaveIntact s (frameMem s 96#64) := fun _ _ => rfl
  have aSaved : SaveIntact s a.mem := by
    rw [am]
    simpa using original.slot_bytes (off := 0) entry
      (Copy.ARM64.readBytes (frameMem s 96#64) (senderAddress s) 32)
      (by rw [Copy.ARM64.readBytes_length]; decide)
  have bSaved : SaveIntact s b.mem := by
    rw [bm]
    exact aSaved.slot_bytes (off := 32) entry (Copy.ARM64.readBytes a.mem (endpointAddress s) 32)
      (by rw [Copy.ARM64.readBytes_length]; decide)
  have atTime : SaveIntact s (runDecoded firstDrawCode b).mem := by
    rw [cm, Discv5.Bucket.ARM64.write64_bytes]
    exact bSaved.slot_bytes (off := 64) entry (Discv5.Bucket.ARM64.wordBytes ((input s).clock + 1#64))
      (by change 64+8≤136; decide)
  have cSaved := atTime.draw entry (by decide) keepC
  have dSaved : SaveIntact s d.mem := by
    rw [dm]
    exact cSaved.slot_bytes (off := 88) entry (Copy.ARM64.readBytes c.mem (protocolAddress s.pc) 6)
      (by rw [Copy.ARM64.readBytes_length]; decide)
  have afterHeader := dSaved.slot_bytes (off := 94) entry [0, 1, 1] (by decide)
  have eSaved : SaveIntact s e.mem := by
    rw [em]
    exact afterHeader.slot_bytes (off := 97) entry
      (Copy.ARM64.readBytes (d.mem.writeBytes (challenge s + 94#64) [0, 1, 1]) (nonceAddress s) 12)
      (by rw [Copy.ARM64.readBytes_length]; decide)
  have atSize : SaveIntact s (runDecoded secondDrawCode e).mem := by
    rw [fm]
    exact eSaved.slot_bytes (off := 109) entry [0, 24] (by decide)
  have fSaved := atSize.draw entry (by decide) keepF
  have gSaved : SaveIntact s g.mem := fSaved.advance fun p near =>
    keepG p (stack_slice_below_frame entry (by decide) near)
  have hSaved : SaveIntact s h.mem := gSaved.advance fun p near =>
    keepH p (frame_slot_apart entry (by decide) near)
  have stack := hsp.trans gsp
  have readSaved (i : Fin 12) : h.mem.canRead (h.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [stack]
    exact hSaved.readable entry i
  have linkSaved : h.mem.read64 (h.sp + 8#64) = s.readReg64 .lr := by
    rw [stack]
    exact hSaved.word entry 1
  obtain ⟨r8, ret, done, sp, memory, state, g8, ambientT⟩ := leave_advance entry hframe hip hlive stack readSaved linkSaved
  let t := runDecoded leaveCode h
  have savedRegs (i : Fin 12) : t.readReg64 (Discv5.Reseed.ARM64.savedRegister i.val) =
      s.readReg64 (Discv5.Reseed.ARM64.savedRegister i.val) := by
    change (runDecoded leaveCode h).readReg64 _ = _
    rw [state]
    exact restore_saved_registers entry hSaved stack _ i
  have ambient := (ambientG.trans ambientH).trans ambientT
  have nonvol : nonvolatile t = nonvolatile s := by
    funext i
    rcases i with ⟨i, bound⟩
    interval_cases i
    · exact ambient.x18
    · exact savedRegs 2
    · exact savedRegs 3
    · exact savedRegs 4
    · exact savedRegs 5
    · exact savedRegs 6
    · exact savedRegs 7
    · exact savedRegs 8
    · exact savedRegs 9
    · exact savedRegs 10
    · exact savedRegs 11
    · exact savedRegs 0
    · exact savedRegs 1
  obtain ⟨q0, eq0, obs0⟩ := wg0
  obtain ⟨q1, eq1, obs1⟩ := wg1
  obtain ⟨q2, eq2, obs2⟩ := wg2
  obtain ⟨q3, eq3, obs3⟩ := wg3
  obtain ⟨q4, eq4, obs4⟩ := wg4
  obtain ⟨q5, eq5, obs5⟩ := wg5
  obtain ⟨q6, eq6, obs6⟩ := wg6
  obtain ⟨q7, eq7, obs7⟩ := wg7
  refine ⟨t, _, ⟨
    r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append r8))))))),
    ret, done, sp, ⟨nonvol, sp, ambient.vectors, ambient.fpsr, ambient.thread⟩, memory ▸ hframe,
    savedRegs,
    ⟨a, b, c, d, e, f, g, h, am, bm, cm, iv, keepC, dm, em, fm, nonce, keepF, keepG, keepH, seq, memory, aReady.mem, cReady.mem, dReady.mem⟩⟩,
    g0.append (g1.append (g2.append (g3.append (g4.append (g5.append (g6.append (g7.append g8))))))), ?_⟩
  refine ⟨a, b, c, d, e, f, g, h, q0, q1, q2, q3, q4, q5, q6, q7,
    aReady, bReady, cReady, dReady, eReady, fReady, gip, glive, gframe, found, hip, stack, done,
    pointerD, pointerE, obs0, obs1, obs2, obs3, obs4, obs5, obs6, obs7, ?_⟩
  rw [eq0, eq1, eq2, eq3, eq4, eq5, eq6, eq7]

theorem serial_stages {s : State} {sha calls} (entry : Entry s sha calls) :
    ∃ t trace, CallStages s t trace ∧ TraceVerified s sha trace := by
  obtain ⟨t, trace, stage, verified, _⟩ := serial_observed_stages entry
  exact ⟨t, trace, stage, verified⟩

end Discv5.ChallengeNew.ARM64
