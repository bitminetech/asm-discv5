import ImportedProofs.Discv5ChallengeNew.ARM64.Authdata

namespace Discv5.ChallengeNew.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (CallAccess)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)
open Discv5.Reseed.ARM64 (restoreCode restoreState return_code sp_mask_of_mod)
set_option maxRecDepth 14000
set_option maxHeartbeats 4400000

theorem lookup_native {s v : State} {sha calls} (entry : Entry s sha calls)
    (frame : Frame s v.mem) (start : v.pc = site s.pc 200) (live : v.status = .Running)
    (found : v.readReg64 .x0 = ((matchedSlot s).map (nodeAddress s)).getD 0#64) :
    Replay s.pc v (decodedEvents (lookupChoice s) v) (runDecoded (lookupChoice s) v) := by
  have loaded := frame_keeps_wrapper entry frame
  have fetched := native_fetch loaded start (by decide)
    (show decodeAt program 200 = some lookupChoiceCode from by decide +kernel)
  have first := wrapper_eval s.pc lookupChoiceCode v
  let mid := Crypto.ChaCha20.ARM64.execute lookupChoiceCode v
  cases selected : matchedSlot s with
  | none =>
    rw [show lookupChoice s = [lookupChoiceCode] by simp [lookupChoice, selected]]
    exact .retire (.localStep (by decide)) live fetched (first.symm ▸ .nil mid)
  | some i =>
    have midPC : mid.pc = site s.pc 204 := by
      have addr : v.readReg64 .x0 = nodeAddress s i := by simpa [selected] using found
      have inRange := ((NodeFind.reference_is_first _ _ i).mp selected).1
      have nz : v.readReg64 .x0 ≠ 0#64 := addr ▸ node_nonzero entry inRange
      have h : runDecoded [lookupChoiceCode] v = mid := rfl
      rw [← h, lookup_choice, if_neg nz]
      simp [State.setPC, start, site, BitVec.add_assoc]
    have finished := lookup_join entry frame start found
    rw [show lookupChoice s = [lookupChoiceCode, lookupLoadCode] by simp [lookupChoice, selected]] at finished ⊢
    have decoded : checkStraightLine program 204 [lookupLoadCode] = true := by decide +kernel
    have tail := native_fragment decoded midPC
      (show (program s.pc).CodeLoaded mid.mem from by
        have h : runDecoded [lookupChoiceCode] v = mid := rfl
        rw [← h, lookup_choice]; exact loaded)
      (finished.2.2.2.1.trans live)
    exact .retire (.localStep (by decide)) live fetched (first.symm ▸ tail)

theorem lookup_granted {s v : State} {sha calls} (entry : Entry s sha calls)
    (frame : Frame s v.mem) (start : v.pc = site s.pc 200) (live : v.status = .Running)
    (found : v.readReg64 .x0 = ((matchedSlot s).map (nodeAddress s)).getD 0#64) :
    TraceVerified s sha (decodedEvents (lookupChoice s) v) := by
  have branchLive : (runDecoded [lookupChoiceCode] v).status = .Running := by
    rw [lookup_choice]
    exact live
  have branch : TraceVerified s sha (decodedEvents [lookupChoiceCode] v) := by
    apply wrapper_pure_verified entry (by decide +kernel) start branchLive (by decide)
    intro op hit q
    have exactOp : op = lookupChoiceCode := List.mem_singleton.mp hit
    subst op
    rfl
  cases selected : matchedSlot s with
  | none => simpa [lookupChoice, selected] using branch
  | some i =>
    have address : v.readReg64 .x0 = nodeAddress s i := by simpa [selected] using found
    have hit := ((NodeFind.reference_is_first _ _ i).mp selected).1
    have nonzero : v.readReg64 .x0 ≠ 0#64 := address ▸ node_nonzero entry hit
    have step : lookupChoice s = [lookupChoiceCode] ++ [lookupLoadCode] := by simp [lookupChoice, selected]
    rw [step, decodedEvents_append]
    apply TraceVerified.append branch
    have next : (runDecoded [lookupChoiceCode] v).pc = site s.pc 204 := by
      rw [lookup_choice, if_neg nonzero]
      simp [State.setPC, start, site, BitVec.add_assoc]
    have done := (lookup_join entry frame start found).2.2.2.1.trans live
    rw [step, Crypto.Poly1305.ARM64.run_append] at done
    apply wrapper_fragment_verified entry (by decide +kernel) next done (by decide)
    intro e seen a loaded
    simp only [decodedEvents, List.mem_cons, List.not_mem_nil, or_false] at seen
    subst e
    simp only [instructionObservation, lookupLoadCode, dataAccesses, List.mem_cons,
      List.not_mem_nil, or_false] at loaded
    subst a
    rw [lookup_choice]
    change DataGranted s sha ⟨false, v.readReg64 .x0 + 112#64, 8⟩
    rw [address]
    intro j fit
    change j < 8 at fit
    have member : tableLoan s ∈ dataRegions s := by simp [dataRegions]
    apply Or.inl
    apply shared_data member
    change (tableLoan s).Contains (nodeAddress s i + 112#64 + BitVec.ofNat 64 j)
    simp only [nodeAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (entry.readValid _ member) _ (by
      change i * 448 + 112 + j < 442 * 448
      change i < 442 at hit
      omega)

theorem store_granted {s v t : State} {sha calls seq} {steps : Nat}
    {trace : List StoreBE.ARM64.Observation} {events : List InstructionObservation}
    (entry : Entry s sha calls) (entered : StoreCall s v seq)
    (actual : StoreBE.ARM64.Call (storeBase s.pc) v t steps trace)
    (observed : events.map observedAccessEvent = trace.map storeAccess) :
    ∀ e ∈ events, CallAccess (scope s sha) (observedAccessEvent e) := by
  have facts := (_root_.ARM64.discv5_store_be.equal.memorySafety _ _ _ _ _
    (store_entry entry entered) actual)
  have member : storeCode s ∈ codeRegions s sha := by simp [storeCode, codeRegions]
  intro e hit
  have seen := List.mem_map_of_mem (f := observedAccessEvent) hit
  rw [observed] at seen
  obtain ⟨event, present, same⟩ := List.mem_map.mp seen
  rw [← same]
  refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
  · rintro p ⟨j, bound, rfl⟩
    exact .inl (shared_code member ((facts.1 event present).2.2 j bound))
  · intro p wrote
    have written : p ∈ trace.filterMap StoreBE.ARM64.Observation.write :=
      List.mem_filterMap.mpr ⟨event, present, wrote⟩
    have within := facts.2.1 p written
    rw [entered.output] at within
    exact ⟨slotLoan s, by simp, regionSlice_inside _ 127 8 entry.slotValid (by change 127 + 8 ≤ 136; decide) _ within⟩

structure StoreObservation (s before : State) (events : List InstructionObservation) : Prop where
  witnessed : ∃ t child native typed steps,
    child = linked before (storeBase s.pc) ∧ StoreCall s child (knownSequence (input s)) ∧
    StoreBE.ARM64.Entry (storeBase s.pc) child ∧
    StoreBE.ARM64.Call (storeBase s.pc) child t steps typed ∧
    events = instructionObservation (.bl (-0x268c#64)) before :: native ∧
    native.map InstructionObservation.pc = typed.map StoreBE.ARM64.Observation.fetch ∧
    native.map observedAccessEvent = typed.map storeAccess

theorem store_native {s v t : State} {sha calls seq steps}
    {trace : List StoreBE.ARM64.Observation} (entry : Entry s sha calls)
    (entered : StoreCall s v seq)
    (actual : StoreBE.ARM64.Call (storeBase s.pc) v t steps trace) :
    ∃ events, Replay s.pc v events t ∧ events.length = steps ∧
      TraceVerified s sha events ∧
      events.map InstructionObservation.pc = trace.map StoreBE.ARM64.Observation.fetch ∧
      events.map observedAccessEvent = trace.map storeAccess := by
  have allowed := (_root_.ARM64.discv5_store_be.equal.effects _ _ _ _ _ (store_entry entry entered) actual).1
  obtain ⟨events, replay, count, observed, points⟩ :=
    store_replay (base := s.pc) actual.retires allowed
  refine ⟨events, replay, count, ⟨store_granted entry entered actual observed, ?_⟩, points, observed⟩
  intro e hit
  have listed := List.mem_map_of_mem (f := InstructionObservation.pc) hit
  rw [points] at listed
  obtain ⟨event, present, eq⟩ := List.mem_map.mp listed
  rw [← eq]
  have safe := (_root_.ARM64.discv5_store_be.equal.memorySafety _ _ _ _ _
    (store_entry entry entered) actual).1 event present
  refine ⟨storeCode s, by simp [codeRegions, storeCode], ?_⟩
  simpa using safe.2.2 0 (by decide)

theorem sequence_advance {s v : State} {sha calls} (entry : Entry s sha calls)
    (frame : Frame s v.mem) (start : v.pc = site s.pc 200) (live : v.status = .Running)
    (sp : v.sp = s.sp - 96#64)
    (found : v.readReg64 .x0 = ((matchedSlot s).map (nodeAddress s)).getD 0#64)
    (pointer : v.readReg64 .x20 = challenge s + 111#64) :
    ∃ t events, Replay s.pc v events t ∧ t.pc = site s.pc 224 ∧
      t.status = .Running ∧ t.sp = v.sp ∧ Frame s t.mem ∧
      t.mem.readBytes (sequenceLoan s).base 8 = StoreBE.encode (knownSequence (input s)) 8 ∧
      (∀ p, ¬(sequenceLoan s).Contains p → t.mem.cells p = v.mem.cells p) ∧ TraceVerified s sha events ∧ PreservedCPU v t ∧
      (∃ child, events = decodedEvents (lookupChoice s) v ++
        (decodedEvents sequenceCode (runDecoded (lookupChoice s) v) ++ child) ∧
        StoreObservation s (runDecoded sequenceCode (runDecoded (lookupChoice s) v)) child) := by
  let mid := runDecoded (lookupChoice s) v
  obtain ⟨ip, memory, stack, running, sequence, x20⟩ := lookup_join entry frame start found
  have choice := lookup_native entry frame start live found
  let post := runDecoded sequenceCode mid
  have args := sequence_arguments mid
  have postIP : post.pc = site s.pc 220 := by
    rw [args.pc, ip]
    simp [site, BitVec.add_assoc]
  have unchanged : post.mem = v.mem := args.mem.trans memory
  have postFrame : Frame s post.mem := unchanged ▸ frame
  have postLive : post.status = .Running := args.live.trans (running.trans live)
  have postStack : post.sp = v.sp := args.sp.trans stack
  have fragment := native_fragment (by decide +kernel : checkStraightLine program 208 sequenceCode = true)
    ip (memory ▸ frame_keeps_wrapper entry frame : (program s.pc).CodeLoaded mid.mem) postLive
  let entered := linked post (storeBase s.pc)
  have before : StoreCall s entered (knownSequence (input s)) := {
    pc := rfl, link := linked_resume postIP, live := postLive, sp := postStack.trans sp,
    mem := postFrame
    pointerArg := (linked_regs _ _ 0 (by decide)).trans
      (by change post.readReg64 .x0 = _; rw [args.x0]; change (runDecoded (lookupChoice s) v).readReg64 .x20 + 16#64 = _; rw [x20, pointer, BitVec.add_assoc]; rfl)
    sequenceArg := (linked_regs _ _ 1 (by decide)).trans (args.x1.trans sequence)
    sizeArg := (linked_regs _ _ 2 (by decide)).trans args.x2
  }
  have displacement : storeBase s.pc - post.pc = -0x268c#64 := by
    rw [postIP, ← (relative_call_adds s.pc).2.2.2.2.2.2.2.1]
    bv_omega
  have branch := native_branch (target := storeBase s.pc) (frame_keeps_wrapper entry postFrame)
    postIP (by decide) (by rw [displacement]; decide +kernel) postLive
  obtain ⟨t, trace, actual, ret, returnedSp, kept, endFrame, result, footprint⟩ :=
    store_advance entry before
  obtain ⟨events, replay, _, granted, listedPC, listedData⟩ := store_native entry before actual
  have endLive : t.status = .Running := (congrArg State.status kept).trans postLive
  refine ⟨t, _, choice.append (fragment.append (branch.append replay)), ret, endLive,
    returnedSp.trans postStack, endFrame, result, ?_, ?_, ?_, ?_⟩
  · intro p away
    exact (footprint p away).trans (congrArg (fun m : Memory => m.cells p) unchanged)
  · apply TraceVerified.append (lookup_granted entry frame start live found)
    apply TraceVerified.append
    · apply wrapper_pure_verified entry (by decide +kernel) ip postLive (by decide)
      intro op hit q
      simp only [sequenceCode, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl <;> rfl
    · exact (bl_verified entry postIP (by decide) _).append granted
  · have choiceSafe : (lookupChoice s).all NodeAdd.ARM64.supportedInstruction = true := by
      cases selected : matchedSlot s <;> simp [lookupChoice, selected] <;> decide +kernel
    have locally := (decoded_preserved (lookupChoice s) v choiceSafe).trans
      (decoded_preserved sequenceCode mid (by decide +kernel))
    have leafVectors := congrArg State.vregs kept
    have leafFPSR := congrArg State.fpsr kept
    have leafThread := congrArg State.tpidrEl0 kept
    have leafX18 := congrArg (fun k : State => k.readReg64 .x18) kept
    have restoredX18 : t.readReg64 .x18 = entered.readReg64 .x18 := by
      simpa (config := {decide := true}) [StoreBE.ARM64.keptState, State.readReg64, Reg.x18, RegFile.read] using leafX18
    exact (locally.trans (linked_preserved _ _)).trans ⟨restoredX18, leafVectors, leafFPSR, leafThread⟩

  · refine ⟨_, ?_, ⟨t, entered, events, trace, _, rfl, before,
      store_entry entry before, actual, rfl, listedPC, listedData⟩⟩
    simp only [displacement, List.cons_append, List.nil_append]
    rfl

theorem leave_matches : leaveCode = restoreCode 96#64 ++ [.ret .lr] := by decide +kernel

theorem leave_advance {s v : State} {sha calls} (entry : Entry s sha calls)
    (frame : Frame s v.mem) (start : v.pc = site s.pc 224) (live : v.status = .Running)
    (stack : v.sp = s.sp - 96#64)
    (readable : ∀ i : Fin 12, v.mem.canRead (v.sp + BitVec.ofNat 64 (8*i.val)) 8 = true)
    (returnWord : v.mem.read64 (v.sp + 8#64) = s.readReg64 .lr) :
    let t := runDecoded leaveCode v
    Replay s.pc v (decodedEvents leaveCode v) t ∧ t.pc = s.readReg64 .lr ∧
      t.status = .Running ∧ t.sp = s.sp ∧ t.mem = v.mem ∧
      t = (restoreState v 96#64).setPC (s.readReg64 .lr) ∧
      TraceVerified s sha (decodedEvents leaveCode v) ∧ PreservedCPU v t := by
  have alignment : v.spAligned = true := by
    apply beq_iff_eq.mpr
    apply sp_mask_of_mod
    rw [stack, Discv5.Reseed.ARM64.stack_address s 96 (by have := entry.frameAvailable; omega)]
    have := entry.stackAligned
    omega
  have eval := return_code v 96#64 alignment readable
  have same : runDecoded leaveCode v = (restoreState v 96#64).setPC (s.readReg64 .lr) := by
    rw [leave_matches, Crypto.Poly1305.ARM64.run_append, eval]
    change (restoreState v 96#64).setPC ((restoreState v 96#64).readReg64 .lr) = _
    have link : (restoreState v 96#64).readReg64 .lr = v.mem.read64 (v.sp + 8#64) := rfl
    rw [link, returnWord]
  have endLive : (runDecoded leaveCode v).status = .Running := by rw [same]; exact live
  refine ⟨native_fragment (by decide +kernel) start (frame_keeps_wrapper entry frame) endLive,
    ?_, endLive, ?_, ?_, same, ?_, decoded_preserved _ _ (by decide +kernel)⟩
  · rw [same]; rfl
  · rw [same]
    change v.sp + 96#64 = s.sp
    rw [stack]
    bv_omega
  · rw [same]; rfl
  · exact wrapper_fragment_verified entry (by decide +kernel) start endLive (by decide) (leave_data entry stack)

end Discv5.ChallengeNew.ARM64
