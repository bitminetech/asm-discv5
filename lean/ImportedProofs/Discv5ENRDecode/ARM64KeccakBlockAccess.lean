import ImportedProofs.Discv5ENRDecode.ARM64KeccakAbsorbAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Keccak256 (wordAddress)
open EthLib.Cryptography.Hash.Keccak (ROUNDS)
open Crypto.Keccak256.ARM64 (Execution BlockEntry CycleEntry PermutationEntry blockCode
  runRoundCode roundCode absorbSetup absorbPrefix absorb_prefix preparePermutation prepare_effect
  permutationCode afterBlock)

private theorem setupReads {base : BitVec 64} {s out : State} {events : List InstructionObservation}
    (path : Execution base s [absorbSetup] events out) :
    ∀ e ∈ events, (observationAccesses e).reads = [] := by
  cases path with
  | step _ _ path =>
      cases path
      simp [absorbSetup, observationAccesses, instructionObservation, dataAccesses]

private theorem prepReads {base : BitVec 64} {s out : State} {events : List InstructionObservation}
    (path : Execution base s preparePermutation events out) :
    ∀ e ∈ events, (observationAccesses e).reads = [] := by
  unfold preparePermutation at path
  cases path with
  | step _ _ path =>
    cases path with
    | step _ _ path =>
      cases path with
      | step _ _ path =>
        cases path with
        | step _ _ path =>
          cases path
          simp [observationAccesses, instructionObservation, dataAccesses]

private theorem postReads {base : BitVec 64} {s out : State} {events : List InstructionObservation}
    (path : Execution base s [afterBlock] events out) :
    ∀ e ∈ events, (observationAccesses e).reads = [] := by
  cases path with
  | step _ _ path =>
    cases path
    simp [afterBlock, observationAccesses, instructionObservation, dataAccesses]

theorem keccakReadyNoReads {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    {events : List InstructionObservation} (empty : ∀ e ∈ events, (observationAccesses e).reads = []) :
    ReplayReady paint known (events.map observationAccesses) := by
  apply keccakReadyWithReads
  intro event included a reads _
  rw [empty event included] at reads
  exact nomatch reads

private theorem setupEffect (s : State) :
    runRoundCode [absorbSetup] s = (s.writeReg64 .x9 0#64).advancePC := by
  simp [runRoundCode, absorbSetup, execInstWithSvc, execMoveWide, State.writeReg]

set_option maxHeartbeats 3500000 in
theorem keccakBlockReady {base : BitVec 64} {s out : State} {code : List Instr}
    {events : List InstructionObservation}
    (path : Execution base s (blockCode code) events out) (identified : roundCode = some code)
    {block : Nat → UInt64} (entry : BlockEntry base s block) (running : s.status = .Running)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (lanes : ∀ k < 200, known (s.sp + BitVec.ofNat 64 k))
    (input : ∀ k < 136, paint (s.readReg64 .x2 + BitVec.ofNat 64 k) = true →
      known (s.readReg64 .x2 + BitVec.ofNat 64 k))
    (constants : ∀ i < ROUNDS, ∀ a ∈ (keccakFrameSpan 0 8).map (wordAddress (base + 0x5c0#64) i + ·),
      paint a = true → known a) :
    ReplayReady paint known (events.map observationAccesses) := by
  unfold Crypto.Keccak256.ARM64.blockCode at path
  simp only [List.append_assoc] at path
  obtain ⟨first, after, rfl, setup, remaining⟩ := splitKeccakExecution path
  obtain ⟨mixEvents, after, rfl, mix, remaining⟩ := splitKeccakExecution remaining
  obtain ⟨prepEvents, after, rfl, prep, remaining⟩ := splitKeccakExecution remaining
  obtain ⟨roundEvents, postEvents, rfl, rounds, post⟩ := splitKeccakExecution remaining
  let initial := runRoundCode [absorbSetup] s
  let mixed := runRoundCode (absorbPrefix 17) initial
  let prepared := runRoundCode preparePermutation mixed
  have initSP : initial.sp = s.sp := by rw [show initial = _ from setupEffect s]; rfl
  have pointer : initial.readReg64 .x2 = s.readReg64 .x2 := by
    rw [show initial = _ from setupEffect s]
    simp (config := { decide := true }) [Reg.x2, Reg.x9]
  have start : CycleEntry base initial 0 := by
    rw [show initial = _ from setupEffect s]
    refine ⟨?_, ?_, entry.access.rebase rfl rfl⟩
    · change s.pc + 4#64 = base + 0xbc#64
      rw [entry.pc, BitVec.add_assoc]
      rfl
    · simp [Reg.x9]
  have fullRead (i : Nat) (inside : i < 17) :
      initial.mem.canRead (wordAddress (initial.readReg64 .x2) i) 8 = true := by
    rw [pointer, show initial.mem = s.mem by rw [show initial = _ from setupEffect s]; rfl]
    exact entry.blockRead i inside
  have distinct (i : Nat) (inside : i < 17) (k : Fin 8) :
      136 ≤ (wordAddress (initial.readReg64 .x2) i + BitVec.ofNat 64 k.val - initial.sp).toNat := by
    rw [pointer, initSP]
    exact entry.separated i inside k
  have live : initial.status = .Running := by rw [show initial = _ from setupEffect s]; exact running
  have absorbed := absorb_prefix base initial start fullRead distinct 17 (by decide) live
  have prepare := prepare_effect mixed
  have frame : prepared.sp = s.sp := by
    rw [show prepared = _ from prepare]
    exact absorbed.stack.trans initSP
  have heldMem : prepared.mem = mixed.mem := by rw [show prepared = _ from prepare]; rfl
  have sample (i : Fin ROUNDS) (k : Fin 8) :
      prepared.mem.cells (wordAddress (base + 0x5c0#64) i.val + BitVec.ofNat 64 k.val) =
        s.mem.cells (wordAddress (base + 0x5c0#64) i.val + BitVec.ofNat 64 k.val) := by
    rw [heldMem]
    have far := Crypto.Keccak256.ARM64.afterRegion (entry.tableOutside i k)
    exact absorbed.outside _ (by rw [initSP]; omega)
  have starting : PermutationEntry base (base + 0x5c0#64) prepared 0 24 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show prepared = _ from prepare]
      change mixed.pc + 16#64 = base + 0xe8#64
      rw [absorbed.next.pc, BitVec.add_assoc]
      rfl
    · rw [show prepared = _ from prepare]
      simp (config := { decide := true }) [State.setPC, State.readReg64, RegFile.read,
        State.writeReg64, RegFile.write, wordAddress]
      rw [show mixed.pc = base + 0xd8#64 from absorbed.next.pc, BitVec.add_assoc]
      rfl
    · rw [show prepared = _ from prepare]
      simp (config := { decide := true }) [State.setPC, State.readReg64, RegFile.read,
        State.writeReg64, RegFile.write]
    · exact absorbed.next.access.rebase (frame.trans (absorbed.stack.trans initSP).symm) heldMem
    · intro i
      rw [canRead_cells_eq prepared.mem s.mem _ _ (fun k bounded => sample i ⟨k, bounded⟩)]
      exact entry.tableRead i
    · intro i
      rw [Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ (sample i)]
      exact entry.tableWords i
    · rw [frame]
      exact entry.tableOutside
  simp only [List.map_append, replayReady_append]
  refine ⟨keccakReadyNoReads (setupReads setup), ?_, keccakReadyNoReads (prepReads prep),
    keccakPermutationReady rounds identified (by decide) starting paint _ ?_ ?_, keccakReadyNoReads (postReads post)⟩
  · apply keccakReadyWithReads
    intro event member a read marked
    obtain ⟨k, valid, address⟩ := keccakAbsorbReads mix start live (by decide) fullRead distinct event member a read
    rcases address with source | lane
    · rw [pointer] at source
      subst a
      exact eager_after_replay (input k valid marked)
    · rw [initSP] at lane
      subst a
      exact eager_after_replay (lanes k (by omega))
  · intro offset listed
    rw [frame]
    obtain ⟨k, fit, rfl⟩ := List.mem_map.mp listed
    change replayWritten _ _ (s.sp + (0#64 + BitVec.ofNat 64 k))
    rw [BitVec.zero_add]
    exact eager_after_replay (eager_after_replay (eager_after_replay (lanes k (List.mem_range.mp fit))))
  · intro i pos a member marked
    exact eager_after_replay (eager_after_replay (eager_after_replay (constants i pos a member marked)))

end Discv5.ENRDecode.ARM64
