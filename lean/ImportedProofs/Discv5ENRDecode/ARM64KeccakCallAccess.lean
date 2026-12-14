import ImportedProofs.Discv5ENRDecode.ARM64KeccakFinalAccess
import ImportedProofs.Discv5ENRDecode.ARM64KeccakReturnAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Keccak256 (Address wordAddress)
open EthLib.Cryptography.Hash.Keccak (ROUNDS RATE_256)
open Crypto.Keccak256.ARM64 (Execution CallEntry frameBase payloadStart initializeCode initialize_call
  runRoundCode roundCode finalBlockCode run_final fullBlocksCode run_full_blocks returnCode callCode)

private theorem initAvailability {base : Address} {s out : State} {events : List InstructionObservation}
    {message : Crypto.Reference.ByteList}
    (path : Execution base s initializeCode events out) (entry : CallEntry base s message)
    (paint : Address → Bool) (known : Address → Prop)
    (header : ∀ k < 16, paint (s.readReg64 .x0 + 8#64 + BitVec.ofNat 64 k) = true →
      known (s.readReg64 .x0 + 8#64 + BitVec.ofNat 64 k)) :
    ReplayReady paint known (events.map observationAccesses) ∧
      ∀ k < 200, replayWritten known (events.map observationAccesses) (frameBase s + BitVec.ofNat 64 k) := by
  obtain ⟨before, after, rfl, stack, headerReads, zeroReads, zeroStores⟩ := keccakInitializeAccess path entry
  constructor
  · rw [List.map_append, replayReady_append]
    refine ⟨?_, keccakReadyNoReads zeroReads⟩
    apply keccakReadyWithReads
    intro event member a read marked
    have included : a ∈ before.flatMap (fun event => (observationAccesses event).reads) :=
      List.mem_flatMap.mpr ⟨event, member, read⟩
    rw [headerReads] at included
    obtain ⟨o, listed, rfl⟩ := List.mem_map.mp included
    obtain ⟨k, small, rfl⟩ := List.mem_map.mp listed
    change paint (s.readReg64 .x0 + (8#64 + BitVec.ofNat 64 k)) = true at marked
    change known (s.readReg64 .x0 + (8#64 + BitVec.ofNat 64 k))
    rw [← BitVec.add_assoc] at marked ⊢
    exact header k (List.mem_range.mp small) marked
  · intro k small
    apply replayWritten_iff.mpr
    have published : frameBase s + BitVec.ofNat 64 k ∈
        after.flatMap (fun event => (observationAccesses event).writes) := by
      rw [zeroStores, stack]
      apply List.mem_map.mpr
      refine ⟨0#64 + BitVec.ofNat 64 k, List.mem_map_of_mem (List.mem_range.mpr small), ?_⟩
      rw [BitVec.zero_add]
    obtain ⟨event, member, stored⟩ := List.mem_flatMap.mp published
    exact .inr ⟨observationAccesses event, List.mem_map_of_mem (List.mem_append_right _ member), stored⟩

set_option maxHeartbeats 5500000 in
theorem keccakCallReady {base : Address} {s out : State} {code : List Instr} {events : List InstructionObservation}
    {message : Crypto.Reference.ByteList} (path : Execution base s (callCode code message.bytes) events out)
    (identified : roundCode = some code) (entry : CallEntry base s message)
    (paint : Address → Bool) (known : Address → Prop)
    (header : ∀ k < 16, paint (s.readReg64 .x0 + 8#64 + BitVec.ofNat 64 k) = true →
      known (s.readReg64 .x0 + 8#64 + BitVec.ofNat 64 k))
    (input : ∀ k < message.bytes.size, paint (payloadStart s message + BitVec.ofNat 64 k) = true →
      known (payloadStart s message + BitVec.ofNat 64 k))
    (constants : ∀ i < ROUNDS, ∀ a ∈ (keccakFrameSpan 0 8).map (wordAddress (base + 0x5c0#64) i + ·),
      paint a = true → known a) :
    ReplayReady paint known (events.map observationAccesses) ∧
      ∀ k < 32, replayWritten known (events.map observationAccesses) (s.readReg64 .x1 + BitVec.ofNat 64 k) := by
  unfold callCode at path
  simp only [List.append_assoc] at path
  obtain ⟨start, _, rfl, setup, remaining⟩ := splitKeccakExecution path
  obtain ⟨blocks, _, rfl, bulk, remaining⟩ := splitKeccakExecution remaining
  obtain ⟨lastBlock, finish, rfl, final, ret⟩ := splitKeccakExecution remaining
  have init := initAvailability setup entry paint known header
  obtain ⟨initial, _, _⟩ := initialize_call s message entry
  obtain ⟨afterBlocks, _, _⟩ := run_full_blocks identified _ message.bytes entry.fits initial
    (message.bytes.size / RATE_256) (Nat.le_refl _)
  have afterFinal := run_final identified _ message.bytes afterBlocks
  obtain ⟨returnReads, returnWrites⟩ := keccakReturnAccess ret
  rw [afterFinal.2.1] at returnReads
  rw [afterFinal.2.2.2.1] at returnWrites
  constructor
  · simp only [List.map_append, replayReady_append]
    refine ⟨init.1, keccakFullBlocksReady bulk identified initial entry.fits (Nat.le_refl _) paint _ init.2
      (fun i bound marked => eager_after_replay (input i bound marked))
      (fun i bound a read marked => eager_after_replay (constants i bound a read marked)),
      keccakFinalBlockReady final identified afterBlocks paint _
        (fun i bound => eager_after_replay (init.2 i bound))
        (fun i bound marked => eager_after_replay (eager_after_replay (input i bound marked)))
        (fun i bound a read marked => eager_after_replay (eager_after_replay (constants i bound a read marked))),
      ?_⟩
    apply keccakReadyWithReads
    intro event member a read _
    have included : a ∈ finish.flatMap (fun event => (observationAccesses event).reads) :=
      List.mem_flatMap.mpr ⟨event, member, read⟩
    rw [returnReads] at included
    obtain ⟨o, listed, rfl⟩ := List.mem_map.mp included
    obtain ⟨k, small, rfl⟩ := List.mem_map.mp listed
    change replayWritten _ _ (frameBase s + (0#64 + BitVec.ofNat 64 k))
    rw [BitVec.zero_add]
    have bound := List.mem_range.mp small
    exact eager_after_replay (eager_after_replay (init.2 k (by omega)))
  · intro k small
    apply replayWritten_iff.mpr
    have published : s.readReg64 .x1 + BitVec.ofNat 64 k ∈
        finish.flatMap (fun event => (observationAccesses event).writes) := by
      rw [returnWrites]
      apply List.mem_map.mpr
      refine ⟨0#64 + BitVec.ofNat 64 k, List.mem_map_of_mem (List.mem_range.mpr small), ?_⟩
      rw [BitVec.zero_add]
    obtain ⟨event, member, stored⟩ := List.mem_flatMap.mp published
    exact .inr ⟨observationAccesses event, List.mem_map_of_mem
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ member))), stored⟩

end Discv5.ENRDecode.ARM64
