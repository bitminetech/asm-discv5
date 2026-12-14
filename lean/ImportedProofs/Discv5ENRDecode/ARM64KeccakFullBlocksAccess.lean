import ImportedProofs.Discv5ENRDecode.ARM64KeccakBlockAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Keccak256 (wordAddress read_laneAt)
open EthLib.Cryptography.Hash.Keccak (ROUNDS RATE_256)
open Crypto.Keccak256.ARM64 (Execution BlockEntry FullBlockEntry blockGuard entered_block_guard
  fullBlockCode fullBlocksCode run_full_blocks runRoundCode roundCode afterRegion)

theorem keccakGuardReads {base : BitVec 64} {s out : State} {events : List InstructionObservation}
    (path : Execution base s blockGuard events out) :
    ∀ e ∈ events, (observationAccesses e).reads = [] := by
  unfold blockGuard at path
  cases path with
  | step _ _ path =>
    cases path with
    | step _ _ path =>
      cases path
      simp [observationAccesses, instructionObservation, dataAccesses]

private theorem fullBlockReady {base frame source output link : BitVec 64} {s out : State} {code : List Instr}
    {events : List InstructionObservation} {message : ByteArray} {index : Nat}
    (path : Execution base s (fullBlockCode code) events out) (identified : roundCode = some code)
    (entry : FullBlockEntry base frame source output link message s index)
    (fits : message.size < 2^64) (within : RATE_256 * (index + 1) ≤ message.size)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (lanes : ∀ k < 200, known (frame + BitVec.ofNat 64 k))
    (input : ∀ k < message.size, paint (source + BitVec.ofNat 64 k) = true →
      known (source + BitVec.ofNat 64 k))
    (constants : ∀ i < ROUNDS, ∀ a ∈ (keccakFrameSpan 0 8).map (wordAddress (base + 0x5c0#64) i + ·),
      paint a = true → known a) :
    ReplayReady paint known (events.map observationAccesses) := by
  let start := RATE_256 * index
  let left := message.size - start
  have bounded : start + 136 ≤ message.size := by simpa [start, Nat.mul_succ, RATE_256] using within
  have fitsCount : left < 2^64 := by dsimp [left]; omega
  have full : 136 ≤ left := by dsimp [left]; omega
  unfold fullBlockCode at path
  obtain ⟨checked, remaining, rfl, guardRun, blockRun⟩ := splitKeccakExecution path
  let guarded := runRoundCode blockGuard s
  have guard := entered_block_guard base s left entry.pc entry.length fitsCount
  rw [if_pos full] at guard
  have pc : guarded.pc = base + 0xb8#64 := by rw [show guarded = _ from guard]; rfl
  have memory : guarded.mem = s.mem := by rw [show guarded = _ from guard]; rfl
  have stack : guarded.sp = s.sp := by rw [show guarded = _ from guard]; rfl
  have regs (r : Reg) : guarded.readReg64 r = s.readReg64 r := by
    rw [show guarded = _ from guard]
    cases s
    cases r <;> rfl
  have stat : guarded.status = s.status := by rw [show guarded = _ from guard]; rfl
  let block (i : Nat) := EthLib.Cryptography.Hash.Keccak.Internal.laneAt message (start + 8 * i)
  have lanePtr (i : Nat) : wordAddress (guarded.readReg64 .x2) i =
      source + BitVec.ofNat 64 (start + 8 * i) := by
    rw [regs, entry.pointer, wordAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
  have bytePtr (i : Nat) (k : Fin 8) : wordAddress (guarded.readReg64 .x2) i + BitVec.ofNat 64 k.val =
      source + BitVec.ofNat 64 (start + 8 * i + k.val) := by
    rw [lanePtr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have ready : BlockEntry base guarded block := by
    refine ⟨pc, entry.access.rebase stack memory, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i inside
      rw [lanePtr, memory]
      exact entry.readable _ _ (by omega)
    · intro i inside
      apply read_laneAt
      intro k
      rw [bytePtr, memory]
      exact entry.bytes _ (by have := k.isLt; omega)
    · intro i inside k
      rw [bytePtr, stack, entry.stack]
      exact Nat.le_trans (by decide) (afterRegion (entry.inputOutside _ (by have := k.isLt; omega)))
    · rw [memory]; exact entry.tableRead
    · rw [memory]; exact entry.table
    · rw [stack, entry.stack]; exact entry.tableOutside
  rw [List.map_append, replayReady_append]
  refine ⟨keccakReadyNoReads (keccakGuardReads guardRun),
    keccakBlockReady blockRun identified ready (stat.trans entry.status) paint _ ?_ ?_ ?_⟩
  · intro k bound
    rw [stack, entry.stack]
    exact eager_after_replay (lanes k bound)
  · intro k bound
    rw [regs, entry.pointer, BitVec.add_assoc, ← BitVec.ofNat_add]
    intro marked
    exact eager_after_replay (input (start + k) (by omega) marked)
  · intro i inside a read marked
    exact eager_after_replay (constants i inside a read marked)

theorem keccakFullBlocksReady {base frame source output link : BitVec 64} {s out : State} {code : List Instr}
    {events : List InstructionObservation} {message : ByteArray} {n : Nat}
    (path : Execution base s (fullBlocksCode code n) events out) (identified : roundCode = some code)
    (entry : FullBlockEntry base frame source output link message s 0)
    (fits : message.size < 2^64) (within : n ≤ message.size / RATE_256)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (lanes : ∀ k < 200, known (frame + BitVec.ofNat 64 k))
    (input : ∀ k < message.size, paint (source + BitVec.ofNat 64 k) = true →
      known (source + BitVec.ofNat 64 k))
    (constants : ∀ i < ROUNDS, ∀ a ∈ (keccakFrameSpan 0 8).map (wordAddress (base + 0x5c0#64) i + ·),
      paint a = true → known a) :
    ReplayReady paint known (events.map observationAccesses) := by
  induction n generalizing events out with
  | zero => cases path; trivial
  | succ n ih =>
      unfold fullBlocksCode at path
      obtain ⟨before, after, rfl, earlier, last⟩ := splitKeccakExecution path
      have bounded : n ≤ message.size / RATE_256 := by omega
      have cap : RATE_256 * (n + 1) ≤ message.size := by
        rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le (by decide : 0 < RATE_256)).mp within
      obtain ⟨current, _, _⟩ := run_full_blocks identified s message fits entry n bounded
      rw [List.map_append, replayReady_append]
      exact ⟨ih earlier bounded, fullBlockReady last identified current fits cap paint _
        (fun k small => eager_after_replay (lanes k small))
        (fun k small marked => eager_after_replay (input k small marked))
        (fun i small a read marked => eager_after_replay (constants i small a read marked))⟩

end Discv5.ENRDecode.ARM64
