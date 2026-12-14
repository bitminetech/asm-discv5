import ImportedProofs.Discv5ENRDecode.ARM64KeccakFullBlocksAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open EthLib.Cryptography.Hash.Keccak (RATE_256)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite)
open Crypto.Keccak256.ARM64 (Execution runRoundCode zeroTailCode zero_region_effect TailEntry
  tailCode tailSetup copyGuard copyBody copyCycle copyPrefix CopyEntry copy_prefix suffixCode)

private theorem setupEffect (s : State) :
    runRoundCode tailSetup s =
      ((s.writeReg64 .x8 (s.sp + 200#64)).writeReg64 .x9 0#64).setPC (s.pc + 8#64) := by
  simp [tailSetup, runRoundCode, execInstWithSvc, execAddSubImm, execMoveWide, evalAddSub,
    State.readReg, State.writeReg, addWithCarry64_add]
  cases s
  simp [State.writeReg64, State.advancePC, State.setPC, BitVec.add_assoc]

private theorem setupReads {base : BitVec 64} {s out : State} {events : List InstructionObservation}
    (path : Execution base s tailSetup events out) :
    ∀ e ∈ events, (observationAccesses e).reads = [] := by
  unfold tailSetup at path
  cases path with
  | step _ _ path =>
    cases path with
    | step _ _ path =>
      cases path
      simp [observationAccesses, instructionObservation, dataAccesses]

private theorem guardRegisters (s : State) (r : Reg) :
    (runRoundCode copyGuard s).readReg64 r = s.readReg64 r := by
  simp only [runRoundCode, copyGuard, List.foldl_cons, List.foldl_nil, execInstWithSvc,
    execAddSubShift, evalAddSub]
  repeat' split
  all_goals cases r <;> rfl

private theorem guardReads {base : BitVec 64} {s out : State} {events : List InstructionObservation}
    (path : Execution base s copyGuard events out) :
    ∀ e ∈ events, (observationAccesses e).reads = [] := by
  unfold copyGuard at path
  cases path with
  | step _ _ path =>
    cases path with
    | step _ _ path =>
      cases path
      simp [observationAccesses, instructionObservation, dataAccesses]

set_option linter.unusedSimpArgs false in
private theorem copyRead {base : BitVec 64} {s out : State} {events : List InstructionObservation}
    (path : Execution base s copyCycle events out) :
    (events.flatMap fun e => (observationAccesses e).reads) = [s.readReg64 .x2 + s.readReg64 .x9] := by
  unfold copyCycle at path
  obtain ⟨first, rest, rfl, guard, body⟩ := splitKeccakExecution path
  have quiet : (first.flatMap fun event => (observationAccesses event).reads) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p read
    obtain ⟨event, member, accessed⟩ := List.mem_flatMap.mp read
    rw [guardReads guard event member] at accessed
    exact nomatch accessed
  rw [List.flatMap_append, quiet, List.nil_append]
  unfold copyBody at body
  cases body with
  | step _ _ body =>
    cases body with
    | step _ _ body =>
      cases body with
      | step _ _ body =>
        cases body with
        | step _ _ body =>
          cases body
          simp [observationAccesses, instructionObservation, dataAccesses, evalAddrMode,
            extendVal, shiftVal, shift64, accessBytes, guardRegisters]

private theorem copyReads {base : BitVec 64} {s out : State} {events : List InstructionObservation}
    {n length : Nat} (path : Execution base s (copyPrefix n) events out)
    (entry : CopyEntry base s length) (fits : n ≤ length) (running : s.status = .Running) :
    ∀ e ∈ events, ∀ a ∈ (observationAccesses e).reads,
      ∃ i < n, a = s.readReg64 .x2 + BitVec.ofNat 64 i := by
  induction n generalizing out events with
  | zero => cases path; simp
  | succ n ih =>
      unfold copyPrefix at path
      obtain ⟨before, after, rfl, earlier, last⟩ := splitKeccakExecution path
      have cursor := copy_prefix s length n entry (by omega) running
      intro e included a read
      rcases List.mem_append.mp included with prior | later
      · obtain ⟨i, small, addr⟩ := ih earlier (by omega) e prior a read
        exact ⟨i, by omega, addr⟩
      · have flattened : a ∈ after.flatMap (fun e => (observationAccesses e).reads) :=
          List.mem_flatMap.mpr ⟨e, later, read⟩
        rw [copyRead last, cursor.source, cursor.index, List.mem_singleton] at flattened
        exact ⟨n, by omega, flattened⟩

set_option linter.unusedSimpArgs false in
private theorem suffixPointer (s : State) :
    (runRoundCode (suffixCode.take 3) s).readReg64 .x8 = s.readReg64 .x8 := by
  simp (config := { decide := true }) [runRoundCode, suffixCode, execInstWithSvc, execLdr,
    execLogicalImm, evalLogical, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, State.writeReg, State.writeReg32, State.writeReg64, State.setMem, State.advancePC,
    State.readReg64, RegFile.read, RegFile.write, Reg.x3, Reg.x8, Reg.x10]
  repeat' split
  all_goals rfl

set_option linter.unusedSimpArgs false in
private theorem suffixReads {base : BitVec 64} {s out : State} {events : List InstructionObservation}
    (path : Execution base s suffixCode events out) :
    (events.flatMap fun event => (observationAccesses event).reads) =
      [s.readReg64 .x8 + s.readReg64 .x3, s.readReg64 .x8 + 135#64] := by
  have splitCode : suffixCode = suffixCode.take 3 ++ suffixCode.drop 3 := (List.take_append_drop _ _).symm
  rw [splitCode] at path
  obtain ⟨before, after, rfl, early, late⟩ := splitKeccakExecution path
  rw [List.flatMap_append]
  have first : (before.flatMap fun e => (observationAccesses e).reads) =
      [s.readReg64 .x8 + s.readReg64 .x3] := by
    simp only [suffixCode, List.take_succ_cons, List.take_zero] at early
    cases early with
    | step _ _ early =>
      cases early with
      | step _ _ early =>
        cases early with
        | step _ _ early =>
          cases early
          simp [observationAccesses, instructionObservation, dataAccesses, evalAddrMode, extendVal,
            shiftVal, shift64, accessBytes]
  have last : (after.flatMap fun e => (observationAccesses e).reads) =
      [(runRoundCode (suffixCode.take 3) s).readReg64 .x8 + 135#64] := by
    generalize (runRoundCode (suffixCode.take 3) s) = pc at late ⊢
    simp only [suffixCode, List.drop_succ_cons, List.drop_zero] at late
    cases late with
    | step _ _ late =>
      cases late with
      | step _ _ late =>
        cases late with
        | step _ _ late =>
          cases late with
          | step _ _ late =>
            cases late with
            | step _ _ late =>
              cases late with
              | step _ _ late =>
                cases late
                simp [observationAccesses, instructionObservation, dataAccesses, evalAddrMode, accessBytes]
  rw [first, last, suffixPointer]
  rfl

set_option maxHeartbeats 4500000 in
theorem keccakTailReady {base : BitVec 64} {s out : State} {events : List InstructionObservation}
    {message : ByteArray} (path : Execution base s (tailCode (message.size % RATE_256)) events out)
    (entry : TailEntry base s message) (running : s.status = .Running)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (source : ∀ k < message.size % RATE_256, paint (s.readReg64 .x2 + BitVec.ofNat 64 k) = true →
      known (s.readReg64 .x2 + BitVec.ofNat 64 k)) :
    ReplayReady paint known (events.map observationAccesses) ∧
    ∀ i < 136, replayWritten known (events.map observationAccesses) (s.sp + 200#64 + BitVec.ofNat 64 i) := by
  let length := message.size % RATE_256
  let scratch := s.sp + 200#64
  let zeroed := writeWords s.mem scratch (fun _ => 0#64) 17
  have short : length < 136 := Nat.mod_lt _ (by decide)
  unfold tailCode at path
  simp only [List.append_assoc] at path
  obtain ⟨clearEvents, _, rfl, zero, remaining⟩ := splitKeccakExecution path
  obtain ⟨setupEvents, _, rfl, setup, remaining⟩ := splitKeccakExecution remaining
  obtain ⟨copyEvents, _, rfl, copy, remaining⟩ := splitKeccakExecution remaining
  obtain ⟨guardEvents, suffixEvents, rfl, guard, finish⟩ := splitKeccakExecution remaining
  let cleared := runRoundCode zeroTailCode s
  have first : cleared = (s.setMem zeroed).setPC (s.pc + 36#64) :=
    zero_region_effect s entry.access 25 8 (by decide)
  let initial := runRoundCode tailSetup cleared
  have second := setupEffect cleared
  have initializedPC : initial.pc = base + 0x7c#64 := by
    rw [show initial = _ from second, first]
    change s.pc + 36#64 + 8#64 = _
    rw [entry.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have mem : initial.mem = zeroed := by rw [show initial = _ from second, first]; rfl
  have buffer : initial.readReg64 .x8 = scratch := by
    rw [show initial = _ from second, first]
    simp (config := { decide := true }) [Reg.x8, Reg.x9, scratch]
  have payload : initial.readReg64 .x2 = s.readReg64 .x2 := by
    rw [show initial = _ from second, first]
    simp (config := { decide := true }) [Reg.x2, Reg.x8, Reg.x9]
  have lengthAt : initial.readReg64 .x3 = BitVec.ofNat 64 length := by
    rw [show initial = _ from second, first]
    simpa (config := { decide := true }) [Reg.x3, Reg.x8, Reg.x9] using entry.count
  have ready : CopyEntry base initial length := by
    refine ⟨initializedPC, lengthAt, short, ?_, ?_, ?_, ?_⟩
    · rw [show initial = _ from second]
      simp [Reg.x9]
    · intro i inside
      rw [payload, mem]
      exact writeWords_canRead _ _ _ _ _ _ (entry.exposed i inside)
    · intro i inside
      rw [buffer, mem, writeWords_canWrite]
      exact entry.scratchWrite i (by omega)
    · intro i inside
      rw [buffer, payload]
      exact entry.outside i inside
  have initLive : initial.status = .Running := by rw [show initial = _ from second, first]; exact running
  have copied := copy_prefix initial length length ready (by omega) initLive
  obtain ⟨_, loads, stores⟩ := keccakZeroAccess zero (Or.inr ⟨rfl, rfl, rfl⟩)
  have initialized (i : Nat) (small : i < 136) :
      replayWritten known (clearEvents.map observationAccesses) (scratch + BitVec.ofNat 64 i) := by
    apply replayWritten_iff.mpr
    right
    have included : scratch + BitVec.ofNat 64 i ∈
        clearEvents.flatMap (fun e => (observationAccesses e).writes) := by
      rw [stores]
      apply List.mem_map.mpr
      refine ⟨200#64 + BitVec.ofNat 64 i, List.mem_map_of_mem (List.mem_range.mpr small), ?_⟩
      exact (BitVec.add_assoc _ _ _).symm
    obtain ⟨event, member, write⟩ := List.mem_flatMap.mp included
    exact ⟨observationAccesses event, List.mem_map_of_mem member, write⟩
  constructor
  · simp only [List.map_append, replayReady_append]
    refine ⟨keccakReadyNoReads loads, keccakReadyNoReads (setupReads setup), ?_,
      keccakReadyNoReads (guardReads guard), ?_⟩
    · apply keccakReadyWithReads
      intro e member a read marked
      obtain ⟨i, small, addr⟩ := copyReads copy ready (Nat.le_refl _) initLive e member a read
      rw [payload] at addr
      subst a
      exact eager_after_replay (eager_after_replay (source i small marked))
    · apply keccakReadyWithReads
      intro e member a read _
      have included : a ∈ suffixEvents.flatMap (fun event => (observationAccesses event).reads) :=
        List.mem_flatMap.mpr ⟨e, member, read⟩
      rw [suffixReads finish, guardRegisters, guardRegisters, copied.destination, buffer, copied.count, lengthAt]
        at included
      simp only [List.mem_cons, List.not_mem_nil, or_false] at included
      rcases included with rfl | equal
      · exact eager_after_replay (eager_after_replay (eager_after_replay (initialized length short)))
      · rw [equal]
        exact eager_after_replay (eager_after_replay (eager_after_replay (initialized 135 (by decide))))
  · intro i small
    apply replayWritten_iff.mpr
    rcases replayWritten_iff.mp (initialized i small) with wasKnown | ⟨e, member, written⟩
    · exact .inl wasKnown
    · refine .inr ⟨e, ?_, written⟩
      rw [List.map_append]
      exact List.mem_append_left _ member

end Discv5.ENRDecode.ARM64
