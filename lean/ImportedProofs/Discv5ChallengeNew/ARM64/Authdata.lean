import ImportedProofs.Discv5ChallengeNew.ARM64.Prefix

namespace Discv5.ChallengeNew.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice)
set_option maxRecDepth 14000
set_option maxHeartbeats 4400000

theorem nonce_advance {s v : State} {sha calls} (entry : Entry s sha calls) (phase : Phase s v 120)
    (pointer : v.readReg64 .x0 = challenge s + 94#64) :
    ∃ t events, Replay s.pc v events t ∧ Phase s t 152 ∧
      t.mem = (v.mem.writeBytes (challenge s + 94#64) [0, 1, 1]).writeBytes (challenge s + 97#64)
        (Copy.ARM64.readBytes (v.mem.writeBytes (challenge s + 94#64) [0, 1, 1]) (nonceAddress s) 12) ∧
      t.readReg64 .x0 = challenge s + 109#64 ∧ TraceVerified s sha events ∧
      (∃ child, events = decodedEvents nonceCode v ++ child ∧
        CopyObservation s (runDecoded nonceCode v) (nonceBytes s) 97 148 (-0x2734#64) child) := by
  have w0 : v.mem.canWrite (v.readReg64 .x0) 1 = true := by
    rw [pointer]
    exact slot_writable entry phase.mem (off := 94) (len := 1) (by decide)
  have w1 : v.mem.canWrite (v.readReg64 .x0 + 1#64) 1 = true := by
    rw [pointer, BitVec.add_assoc]
    exact slot_writable entry phase.mem (off := 95) (len := 1) (by decide)
  have w2 : v.mem.canWrite (v.readReg64 .x0 + 2#64) 1 = true := by
    rw [pointer, BitVec.add_assoc]
    exact slot_writable entry phase.mem (off := 96) (len := 1) (by decide)
  have args := nonce_arguments v w0 w1 w2
  have frame : Frame s (v.mem.writeBytes (v.readReg64 .x0) [0, 1, 1]) := by
    rw [pointer]
    exact phase.mem.writeBytes_slot (off := 94) entry [0, 1, 1] (by decide)
  obtain ⟨body, ready⟩ := after_linear entry phase (by decide +kernel) (by decide +kernel)
    args (nonce_registers v w0 w1 w2) frame (.writeBytes _ _ _)
  obtain ⟨t, trace, native, next, memory, advanced, _, _, granted, child⟩ :=
    copy_stage (off := 148) (offset := 97) (src := nonceBytes s) (delta := -0x2734#64)
      entry ready (by simp [dataRegions]) (by change 97 + 12 ≤ 135; decide)
      (by decide) (by decide) (by decide +kernel)
      (relative_call_adds s.pc).2.2.2.2.1
      (by simpa [pointer, regionSlice, slotLoan, BitVec.add_assoc] using args.x0)
      (by simpa [phase.x22, nonceAddress, nonceBytes, BitVec.add_assoc] using args.x1)
      (by rw [args.x2]; rfl)
  refine ⟨t, _, body.append native, next, ?_, ?_, ?_, ?_⟩
  · rw [memory, args.mem, pointer]
    rfl
  · rw [advanced]
    change challenge s + 97#64 + 12#64 = _
    bv_omega
  · exact TraceVerified.append (wrapper_fragment_verified entry (by decide +kernel) phase.pc
      ready.live (by decide) (nonce_data entry pointer w0 w1)) granted
  · exact ⟨_, rfl, child⟩

theorem id_nonce_advance {s v : State} {sha calls} (entry : Entry s sha calls)
    (phase : Phase s v 152) (pointer : v.readReg64 .x0 = challenge s + 109#64) :
    let u := runDecoded secondDrawCode v
    ∃ t events, Replay s.pc v events t ∧ Phase s t 188 ∧
      u.mem = v.mem.writeBytes (challenge s + 109#64) [0, 24] ∧
      DrawResult s u.mem t.mem 111 ∧
      (∀ p, ¬(childStack s).Contains p → ¬(counterBytes s).Contains p →
        ¬(regionSlice (slotLoan s) 111 16).Contains p → t.mem.cells p = u.mem.cells p) ∧
      t.readReg64 .x20 = challenge s + 111#64 ∧ TraceVerified s sha events ∧
      (∃ child, events = decodedEvents secondDrawCode v ++ child ∧
        RandomObservation s (runDecoded secondDrawCode v) sha calls 111 184 (-0x2488#64) child) := by
  dsimp only
  have w0 : v.mem.canWrite (v.readReg64 .x0) 1 = true := by
    rw [pointer]
    exact slot_writable entry phase.mem (off := 109) (len := 1) (by decide)
  have w1 : v.mem.canWrite (v.readReg64 .x0 + 1#64) 1 = true := by
    rw [pointer, BitVec.add_assoc]
    exact slot_writable entry phase.mem (off := 110) (len := 1) (by decide)
  obtain ⟨args, x20⟩ := second_draw_arguments v w0 w1
  have frame : Frame s (v.mem.writeBytes (v.readReg64 .x0) [0, 24]) := by
    rw [pointer]
    exact phase.mem.writeBytes_slot (off := 109) entry [0, 24] (by decide)
  obtain ⟨body, ready⟩ := after_linear entry phase (by decide +kernel) (by decide +kernel)
    args (second_registers v w0 w1) frame (.writeBytes _ _ _)
  obtain ⟨t, events, native, next, functional, footprint, owned, granted, child⟩ :=
    random_stage (off := 184) (offset := 111) (delta := -0x2488#64)
      entry ready (by decide) (by decide) (by decide +kernel)
      (relative_call_adds s.pc).2.2.2.2.2.1
      (args.x0.trans phase.x21)
      (by simpa [pointer, regionSlice, slotLoan, BitVec.add_assoc] using args.x1)
      args.x2
  refine ⟨t, _, body.append native, next, ?_, functional, footprint, ?_, ?_, ?_⟩
  · rw [args.mem, pointer]
  · rw [owned, x20, pointer, BitVec.add_assoc]
    rfl
  · exact TraceVerified.append (wrapper_fragment_verified entry (by decide +kernel) phase.pc
      ready.live (by decide) (second_draw_data entry pointer w0)) granted
  · exact ⟨_, rfl, child⟩

structure FindObservation (s before : State) (events : List InstructionObservation) : Prop where
  witnessed : ∃ t child native typed,
    child = linked before (nodeFindBase s.pc) ∧ FindCall s child ∧
    NodeFind.ARM64.Entry child ∧ NodeFind.ARM64.Completed child t typed ∧
    events = instructionObservation (.bl (-0x884#64)) before :: native ∧
    native.map InstructionObservation.pc = typed.map Bucket.ARM64.Access.pc ∧
    native.map observedAccessEvent = typed.map findAccess

theorem find_native {s v t : State} {sha calls} {trace : List NodeFind.ARM64.Access}
    (entry : Entry s sha calls) (call : FindCall s v) (actual : NodeFind.ARM64.Completed v t trace) :
    ∃ events, Replay s.pc v events t ∧ events.length = trace.length ∧
      TraceVerified s sha events ∧
      events.map InstructionObservation.pc = trace.map Bucket.ARM64.Access.pc ∧
      events.map observedAccessEvent = trace.map findAccess := by
  have admitted := find_entry entry call
  have classified := NodeFind.ARM64.classified_completed admitted actual
  have memory := (_root_.ARM64.discv5_node_find.equal.memorySafety _ _ _ admitted actual).1
  obtain ⟨events, replay, count, observed, points⟩ := find_replay (base := s.pc) classified
  refine ⟨events, replay, count, ⟨?_, ?_⟩, points, observed⟩
  · intro e seen
    have present := List.mem_map_of_mem (f := observedAccessEvent) seen
    rw [observed] at present
    obtain ⟨event, inTrace, eq⟩ := List.mem_map.mp present
    rw [← eq]
    have grant := memory event inTrace
    have stackByte (a : Word) (inStack : (NodeFind.ARM64.stack v).Contains a) :
        (scope s sha).exclusive a := by
      have within : (findStack s).Contains a := call.stack ▸ inStack
      exact ⟨stackBytes s, by simp, find_stack_inside entry within⟩
    refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
    · rintro p (⟨j, fit, rfl⟩ | ⟨a, width, addr, j, fit, rfl⟩)
      · rcases grant.1 j fit with own | child
        · apply Or.inl
          apply shared_code (region := findCode s) (by simp [codeRegions, findCode])
          unfold NodeFind.ARM64.callerCode at own
          rw [call.pc] at own
          exact own
        · apply Or.inl
          apply shared_code (region := compareCode s) (by simp [codeRegions, compareCode])
          unfold NodeFind.ARM64.calleeCode at child
          rw [call.pc] at child
          exact child
      · rcases (grant.2.2.1 a width addr).2 j fit with context | sender | table | stack
        · apply Or.inl
          apply shared_data (region := rootBytes s) (by simp [dataRegions])
          unfold NodeFind.ARM64.contextLoan at context
          rw [call.context] at context
          exact context
        · apply Or.inl
          apply shared_data (region := senderBytes s) (by simp [dataRegions])
          unfold NodeFind.ARM64.needleLoan NodeFind.ARM64.needle at sender
          rw [call.senderArg] at sender
          exact sender
        · apply Or.inl
          apply shared_data (region := tableLoan s) (by simp [dataRegions])
          unfold NodeFind.ARM64.tableLoan at table
          rw [call.table entry] at table
          exact table
        · exact .inr (stackByte _ stack)
    · rintro p ⟨a, width, write, j, fit, rfl⟩
      exact stackByte _ ((grant.2.2.2 a width write).2 j fit)
  · intro e seen
    have listed := List.mem_map_of_mem (f := InstructionObservation.pc) seen
    rw [points] at listed
    obtain ⟨event, present, exactPC⟩ := List.mem_map.mp listed
    rw [← exactPC]
    have located := (memory event present).1 0 (by decide)
    change NodeFind.ARM64.CodeRegion v (event.pc + 0#64) at located
    rw [BitVec.add_zero] at located
    rcases located with own | child
    · refine ⟨findCode s, by simp [codeRegions, findCode], ?_⟩
      unfold NodeFind.ARM64.callerCode at own
      rw [call.pc] at own
      exact own
    · refine ⟨compareCode s, by simp [codeRegions, compareCode], ?_⟩
      unfold NodeFind.ARM64.calleeCode at child
      rw [call.pc] at child
      exact child

theorem lookup_advance {s v : State} {sha calls} (entry : Entry s sha calls)
    (phase : Phase s v 188) (pointer : v.readReg64 .x20 = challenge s + 111#64) :
    ∃ t events, Replay s.pc v events t ∧ t.pc = site s.pc 200 ∧ t.status = .Running ∧
      t.sp = s.sp - 96#64 ∧ Frame s t.mem ∧
      t.readReg64 .x0 = ((matchedSlot s).map (nodeAddress s)).getD 0#64 ∧
      t.readReg64 .x20 = challenge s + 111#64 ∧
      (∀ p, ¬(findStack s).Contains p → t.mem.cells p = v.mem.cells p) ∧ TraceVerified s sha events ∧ PreservedCPU s t ∧
      (∃ child, events = decodedEvents lookupCode v ++ child ∧
        FindObservation s (runDecoded lookupCode v) child) := by
  have args := lookup_arguments v
  obtain ⟨body, ready⟩ := after_linear entry phase (by decide +kernel) (by decide +kernel)
    args (lookup_registers v) phase.mem (.refl _)
  let u := runDecoded lookupCode v
  let linkedState := linked u (nodeFindBase s.pc)
  have before : FindCall s linkedState := {
    pc := rfl, link := linked_resume ready.pc, live := ready.live, sp := ready.sp
    mem := ready.mem, reads := ready.reads
    contextArg := (linked_regs _ _ 0 (by decide)).trans (args.x0.trans phase.x28)
    senderArg := (linked_regs _ _ 1 (by decide)).trans
      (by simpa [phase.x22, senderAddress, BitVec.add_assoc] using args.x1)
  }
  obtain ⟨t, trace, actual, _, pc, sp, keptCPU, regs, result, frame, outside⟩ :=
    find_advance entry before
  have branch := linked_branch_at entry ready (by decide) (by decide +kernel)
    (relative_call_adds s.pc).2.2.2.2.2.2.1
  obtain ⟨events, replay, _, granted, listedPC, listedData⟩ := find_native entry before actual
  have same : u.readReg64 .x20 = v.readReg64 .x20 := by rfl
  refine ⟨t, _, body.append (branch.append replay), pc, actual.2.2, sp.trans ready.sp, frame,
    result, (regs 20 (by decide)).trans ((linked_regs _ _ 20 (by decide)).trans (same.trans pointer)), ?_, ?_, ?_, ?_⟩
  · intro p away
    have kept := outside p away
    change t.mem.cells p = u.mem.cells p at kept
    exact kept.trans (congrArg (fun m : Memory => m.cells p) args.mem)
  · apply TraceVerified.append
    · apply wrapper_pure_verified entry (by decide +kernel) phase.pc ready.live (by decide)
      intro op hit q
      simp only [lookupCode, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl <;> rfl
    · exact (bl_verified entry ready.pc (by decide) _).append granted
  · have vectors := congrArg State.vregs keptCPU
    have fpsr := congrArg State.fpsr keptCPU
    have thread := congrArg State.tpidrEl0 keptCPU
    exact (ready.preserved.trans (linked_preserved _ _)).trans
      ⟨regs 18 (by decide), vectors, fpsr, thread⟩

  · exact ⟨_, rfl, ⟨t, linkedState, events, trace, rfl, before, find_entry entry before,
      actual, rfl, listedPC, listedData⟩⟩

end Discv5.ChallengeNew.ARM64
