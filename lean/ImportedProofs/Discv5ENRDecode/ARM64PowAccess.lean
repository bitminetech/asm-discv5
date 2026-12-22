import ImportedProofs.Discv5ENRDecode.ARM64PowLoopAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append saveCode restoreCode
  frameEnterEvents frameReturnEvents save_code_events restore_code_events)
open Crypto.Secp256k1.ModPow.ARM64
open Crypto.Poly1305.ARM64 (run_append)

theorem knownFromEarlier {known : BitVec 64 → Prop}
    {first all : List InstructionObservation} (sub : ∀ e ∈ first, e ∈ all) {a : BitVec 64}
    (knownEarlier : replayWritten known (first.map observationAccesses) a) :
    replayWritten known (all.map observationAccesses) a := by
  apply replayWritten_iff.mpr
  rcases replayWritten_iff.mp knownEarlier with held | ⟨event, member, write⟩
  · exact .inl held
  · obtain ⟨e, inc, rfl⟩ := List.mem_map.mp member
    exact .inr ⟨_, List.mem_map_of_mem (sub e inc), write⟩

private theorem powEntryFrame {base : BitVec 64} (c : Invocation base) :
    decodedEvents (saveCode 96) c.cpu = frameEnterEvents c.cpu.pc c.cpu.sp 96 := by
  have aligned : c.cpu.spAligned = true := by
    change (c.cpu.sp &&& 15#64 == 0#64) = true
    rw [mask_aligned _ c.stackAlignment]
    rfl
  have frame := Crypto.HMACSHA256.stackRegion_aligned c.cpu.sp 96 c.stackAlignment
    (by decide) (by have := c.stackSize; omega)
  exact save_code_events _ _ aligned (mask_aligned _ frame) c.savedWrites

private theorem powEntryReady {base : BitVec 64} (c : Invocation base) (paint : BitVec 64 → Bool)
    (known : BitVec 64 → Prop) (operand : availableSpan paint known (c.cpu.readReg64 .x0) 32)
    (table : availableSpan paint known (c.cpu.readReg64 .x2) 72) :
    ReplayReady paint known ((decodedEvents enter c.cpu).map observationAccesses) ∧
    (∀ i < 32, replayWritten known ((decodedEvents enter c.cpu).map observationAccesses)
      (c.loopStart.sp + BitVec.ofNat 64 i)) ∧
    (∀ i < 32, replayWritten known ((decodedEvents enter c.cpu).map observationAccesses)
      (c.loopStart.sp + 32#64 + BitVec.ofNat 64 i)) := by
  let first := decodedEvents (saveCode 96 ++ allocate) c.cpu
  let s := opened c.cpu
  let beforeOne := runDecoded copyBase s
  let firstCopy := decodedEvents copyBase s
  let secondCopy := decodedEvents copyInitial beforeOne
  have entryCode : enter = (((saveCode 96 ++ allocate) ++ copyBase) ++ copyInitial) ++ counterInit := rfl
  have trace : decodedEvents enter c.cpu =
      ((first ++ firstCopy) ++ secondCopy) ++ decodedEvents counterInit (runDecoded copyInitial beforeOne) := by
    rw [entryCode, decodedEvents_append, decodedEvents_append, decodedEvents_append, run_append, run_append]
    rfl
  have firstSafe : ReplayReady paint known (first.map observationAccesses) := by
    apply keccakReadyNoReads
    intro e member
    change e ∈ decodedEvents (saveCode 96 ++ allocate) c.cpu at member
    rw [decodedEvents_append, powEntryFrame c, List.mem_append] at member
    rcases member with saved | allocating
    · exact armFrameEnterNoReads _ _ _ _ saved
    · exact wrapperNoRead_events (ops := allocate) (by decide +kernel) _ _ allocating
  let afterFirst := replayWritten known (first.map observationAccesses)
  have baseRead : availableSpan paint afterFirst (s.readReg64 .x0 + (0#12).zeroExtend 64) 32 := by
    change availableSpan paint afterFirst ((opened c.cpu).readReg64 .x0 + 0#64) 32
    rw [c.open_frame.base, BitVec.add_zero]
    exact availableSpan_after operand _
  have firstEffect := powCopyReady s .sp .x0 0 0 (by decide) paint afterFirst baseRead
  have copiedBase := copy_effect s .sp .x0 0 0 (by decide)
    (by simpa using c.open_operands.base) (by simpa using c.open_operands.baseWrites)
  have oneTable : beforeOne.readReg64 .x21 = s.readReg64 .x21 := copiedBase.saved ⟨3, by decide⟩
  let afterCopy := replayWritten known ((first ++ firstCopy).map observationAccesses)
  have oneRead : availableSpan paint afterCopy (beforeOne.readReg64 .x21 + (40#12).zeroExtend 64) 32 := by
    intro i small marked
    rw [oneTable, c.open_frame.table, BitVec.add_assoc, ← show BitVec.ofNat 64 40 = (40#12).zeroExtend 64 from rfl,
      ← BitVec.ofNat_add] at marked ⊢
    exact availableSpan_after table _ (40 + i) (by omega) marked
  have secondEffect := powCopyReady beforeOne .sp .x21 32 40 (by decide) paint afterCopy oneRead
  have beforeOneStack : beforeOne.sp = s.sp := copiedBase.stack
  constructor
  · rw [trace, List.map_append, replayReady_append, List.map_append, replayReady_append]
    refine ⟨⟨?_, secondEffect.1⟩, ?_⟩
    · rw [List.map_append, replayReady_append]
      exact ⟨firstSafe, firstEffect.1⟩
    · exact keccakReadyNoReads (wrapperNoRead_events (ops := counterInit) (by decide +kernel) _)
  constructor
  · intro i small
    have wrote := firstEffect.2 i small
    change replayWritten afterFirst (firstCopy.map observationAccesses)
      (s.sp + 0#64 + BitVec.ofNat 64 i) at wrote
    rw [BitVec.add_zero] at wrote
    rw [c.initialized.initialized.stack, trace]
    apply knownFromEarlier (first := first ++ firstCopy) (fun e h => List.mem_append_left _ (List.mem_append_left _ h))
    rw [List.map_append, replayWritten_append]
    exact wrote
  · intro i small
    have wrote := secondEffect.2 i small
    change replayWritten afterCopy (secondCopy.map observationAccesses)
      (beforeOne.sp + 32#64 + BitVec.ofNat 64 i) at wrote
    rw [beforeOneStack] at wrote
    rw [c.initialized.initialized.stack, trace]
    apply knownFromEarlier (first := (first ++ firstCopy) ++ secondCopy) (fun e h => List.mem_append_left _ h)
    rw [List.map_append, replayWritten_append]
    exact wrote

attribute [local irreducible] Invocation.loopStart Invocation.loopEnd loopTrace

private theorem powLeaveReady (initial terminal : State)
    (stackEnd : terminal.sp + 96#64 = initial.sp - 96#64)
    (dst : terminal.readReg64 .x19 = initial.readReg64 .x3)
    (aligned : (terminal.sp + 96#64) &&& 15#64 = 0#64)
    (readAcc : Crypto.P256.ModAdd.ARM64.ReadBlock terminal.mem (terminal.sp + 32#64))
    (writeDst : Crypto.P256.ModAdd.ARM64.WriteBlock terminal.mem (terminal.readReg64 .x19))
    (readSaved : ∀ i : Fin 12, terminal.mem.canRead
      (terminal.sp + 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (before : List InstructionObservation) (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (knownAcc : availableSpan paint (replayWritten known (before.map observationAccesses)) (terminal.sp + 32#64) 32)
    (frameMembers : ∀ e ∈ frameEnterEvents initial.pc initial.sp 96, e ∈ before) :
    ReplayReady paint (replayWritten known (before.map observationAccesses))
      ((decodedEvents leave terminal).map observationAccesses) ∧
    ∀ i < 32, replayWritten known ((before ++ decodedEvents leave terminal).map observationAccesses)
      (initial.readReg64 .x3 + BitVec.ofNat 64 i) := by
  let afterBefore := replayWritten known (before.map observationAccesses)
  have copied := powCopyReady terminal .x19 .sp 0 32 (by decide) paint afterBefore knownAcc
  let atRestore := runDecoded popLocal (runDecoded outputCopy terminal)
  have atRestoreSP : atRestore.sp = initial.sp - 96#64 := by
    have copy := copy_effect terminal .x19 .sp 0 32 (by decide)
      (by simpa using readAcc) (by simpa using writeDst)
    change (runDecoded popLocal (runDecoded outputCopy terminal)).sp = _
    rw [popLocal_effect]
    change (runDecoded outputCopy terminal).sp + 96#64 = _
    rw [outputCopy, copy.stack, stackEnd]
  have atRestoreAlign : atRestore.spAligned = true := by
    change (atRestore.sp &&& 15#64 == 0#64) = true
    rw [atRestoreSP, ← stackEnd, aligned]
    rfl
  have readable (i : Fin 12) :
      atRestore.mem.canRead (atRestore.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    have copy := copy_effect terminal .x19 .sp 0 32 (by decide)
      (by simpa using readAcc) (by simpa using writeDst)
    have spEq : atRestore.sp = terminal.sp + 96#64 := atRestoreSP.trans stackEnd.symm
    have memEq : atRestore.mem = outputMemory terminal := by
      change (runDecoded popLocal (runDecoded outputCopy terminal)).mem = _
      rw [popLocal_effect]
      change (runDecoded outputCopy terminal).mem = outputMemory terminal
      have h := copy.memory
      change (runDecoded outputCopy terminal).mem = Crypto.P256.ModAdd.ARM64.writeLimbs terminal.mem
        (terminal.readReg64 .x19 + 0#64) (Crypto.P256.ModAdd.ARM64.readLimbs terminal.mem
          (terminal.sp + 32#64)) at h
      rw [BitVec.add_zero] at h
      exact h
    rw [spEq, memEq]
    unfold outputMemory
    exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ (readSaved i)
  let outCopy := decodedEvents outputCopy terminal
  let pop := decodedEvents popLocal (runDecoded outputCopy terminal)
  let restore := frameReturnEvents atRestore.pc (initial.sp - 96#64) 96 (atRestore.mem.read64 (atRestore.sp + 8#64))
  have leaveTrace : decodedEvents leave terminal = (outCopy ++ pop) ++ restore := by
    rw [exit_shape, decodedEvents_append, decodedEvents_append, run_append,
      restore_code_events _ _ atRestoreAlign readable]
    unfold restore
    rw [atRestoreSP]
  constructor
  · rw [leaveTrace, List.map_append, replayReady_append]
    constructor
    · rw [List.map_append, replayReady_append]
      exact ⟨copied.1, keccakReadyNoReads (wrapperNoRead_events (ops := popLocal) (by decide +kernel) _)⟩
    · apply keccakReadyWithReads
      intro e member a read _
      obtain ⟨prior, recorded, wrote⟩ := armFrameReturnReads _ _ _ _ _ e member a read
      exact replayWritten_iff.mpr (.inl (replayWritten_iff.mpr (.inr
        ⟨_, List.mem_map_of_mem (frameMembers prior recorded), wrote⟩)))
  · intro i small
    have wrote := copied.2 i small
    change replayWritten afterBefore (outCopy.map observationAccesses)
      (terminal.readReg64 .x19 + 0#64 + BitVec.ofNat 64 i) at wrote
    rw [BitVec.add_zero, dst] at wrote
    rw [leaveTrace]
    apply knownFromEarlier (first := before ++ outCopy)
    · intro e member
      rcases List.mem_append.mp member with prior | output
      · exact List.mem_append_left _ prior
      · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ output))
    · rw [List.map_append, replayWritten_append]
      exact wrote

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem powInvocationReady {base : BitVec 64} (c : Invocation base) (paint : BitVec 64 → Bool)
    (known : BitVec 64 → Prop) (operand : availableSpan paint known (c.cpu.readReg64 .x0) 32)
    (exp : availableSpan paint known (c.cpu.readReg64 .x1) 32)
    (table : availableSpan paint known (c.cpu.readReg64 .x2) 72) :
    ReplayReady paint known (c.trace.map observationAccesses) ∧
    ∀ i < 32, replayWritten known (c.trace.map observationAccesses) (c.cpu.readReg64 .x3 + BitVec.ofNat 64 i) := by
  let opening := decodedEvents enter c.cpu
  let rounds := loopTrace 256 c.loopStart
  let afterEntry := replayWritten known (opening.map observationAccesses)
  let afterRounds := replayWritten known ((opening ++ rounds).map observationAccesses)
  obtain ⟨entryReady, localKnown, accKnown⟩ := powEntryReady c paint known operand table
  have localBase : availableSpan paint afterEntry c.loopStart.sp 32 := fun i small _ => localKnown i small
  have acc : availableSpan paint afterEntry (c.loopStart.sp + 32#64) 32 := fun i small _ => accKnown i small
  have fixedExp : availableSpan paint afterEntry (c.loopStart.readReg64 .x20) 32 := by
    rw [c.initialized.initialized.exponent, c.open_frame.exponent]
    exact availableSpan_after exp _
  have fixedTable : availableSpan paint afterEntry (c.loopStart.readReg64 .x21) 40 := by
    rw [c.initialized.initialized.table, c.open_frame.table]
    exact fun i small => availableSpan_after table _ i (by omega)
  have roundsReady := powLoopReady 256 c.loopStart (by decide) c.initialized.ready
    c.initialized.initialized.index paint afterEntry localBase acc fixedExp fixedTable
  have knownAcc : availableSpan paint afterRounds (c.loopEnd.sp + (32#12).zeroExtend 64) 32 := by
    change availableSpan paint (replayWritten known ((opening ++ rounds).map observationAccesses))
      (c.loopEnd.sp + 32#64) 32
    rw [c.loop_result.stack, List.map_append, replayWritten_append]
    exact availableSpan_after acc _
  have frameMembers : ∀ e ∈ frameEnterEvents c.cpu.pc c.cpu.sp 96, e ∈ opening := by
    intro e member
    change e ∈ decodedEvents enter c.cpu
    rw [enter_shape]
    simp only [decodedEvents_append, powEntryFrame c]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ member)))
  have stackEnd : c.loopEnd.sp + 96#64 = c.cpu.sp - 96#64 := by rw [c.loop_stack]; bv_omega
  have leave := powLeaveReady c.cpu c.loopEnd stackEnd c.loop_dest c.restoreAligned
    c.loop_result.ready.accReads c.resultWritable c.restoreReadable (opening ++ rounds) paint known knownAcc
    (fun e member => List.mem_append_left _ (frameMembers e member))
  refine ⟨?_, leave.2⟩
  change ReplayReady paint known (((opening ++ rounds) ++ decodedEvents Crypto.Secp256k1.ModPow.ARM64.leave c.loopEnd).map observationAccesses)
  rw [List.map_append, replayReady_append]
  refine ⟨?_, leave.1⟩
  rw [List.map_append, replayReady_append]
  exact ⟨entryReady, roundsReady⟩

end Discv5.ENRDecode.ARM64
