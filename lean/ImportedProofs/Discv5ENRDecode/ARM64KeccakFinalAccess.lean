import ImportedProofs.Discv5ENRDecode.ARM64KeccakTailAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Keccak256 (Address wordAddress finalLane)
open EthLib.Cryptography.Hash.Keccak (ROUNDS RATE_256)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Keccak256.ARM64 (Execution FullBlockEntry BlockEntry RoundAccess OutsideFrameWords
  runRoundCode roundCode finalBlockCode blockGuard entered_block_guard tailCode TailEntry prepare_tail afterRegion)

private theorem scratch_distance {frame p : Address} (outside : OutsideFrameWords frame p) :
    136 ≤ (p - (frame + 200#64)).toNat := by
  have apart := afterRegion outside
  change 136 ≤ (p - (frame + BitVec.ofNat 64 200)).toNat
  rw [copy_offset_distance _ _ 200 (by omega)]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem keccakFinalBlockReady {base frame input output link : Address} {code : List Instr}
    {cpu out : State} {events : List InstructionObservation} {message : ByteArray}
    (path : Execution base cpu (finalBlockCode code (message.size % RATE_256)) events out)
    (identified : roundCode = some code)
    (entry : FullBlockEntry base frame input output link message cpu (message.size / RATE_256))
    (paint : Address → Bool) (known : Address → Prop)
    (lanes : ∀ k < 200, known (frame + BitVec.ofNat 64 k))
    (sourceKnown : ∀ k < message.size, paint (input + BitVec.ofNat 64 k) = true →
      known (input + BitVec.ofNat 64 k))
    (constants : ∀ i < ROUNDS, ∀ a ∈ (keccakFrameSpan 0 8).map (wordAddress (base + 0x5c0#64) i + ·),
      paint a = true → known a) :
    ReplayReady paint known (events.map observationAccesses) := by
  unfold finalBlockCode at path
  simp only [List.append_assoc] at path
  obtain ⟨guards, afterGuard, rfl, guardRun, afterGuardRun⟩ := splitKeccakExecution path
  obtain ⟨tails, blocks, rfl, tailRun, blockRun⟩ := splitKeccakExecution afterGuardRun
  let remaining := message.size % RATE_256
  let start := RATE_256 * (message.size / RATE_256)
  have short : remaining < 136 := Nat.mod_lt _ (by decide)
  have divide : start + remaining = message.size := Nat.div_add_mod _ _
  have length : cpu.readReg64 .x3 = BitVec.ofNat 64 remaining := by
    rw [entry.length]
    congr 1
    omega
  let checked := runRoundCode blockGuard cpu
  have guard := entered_block_guard base cpu remaining entry.pc length (by omega)
  rw [if_neg (by omega : ¬136 ≤ remaining)] at guard
  have atTail : checked.pc = base + 0x50#64 := by rw [show checked = _ from guard]; rfl
  have memory : checked.mem = cpu.mem := by rw [show checked = _ from guard]; rfl
  have stack : checked.sp = frame := by rw [show checked = _ from guard]; exact entry.stack
  have keepReg (r : Arm64.Reg) : checked.readReg64 r = cpu.readReg64 r := by
    rw [show checked = _ from guard]
    cases cpu; cases r <;> rfl
  have status : checked.status = .Running := by rw [show checked = _ from guard]; exact entry.status
  have addr (i : Nat) : checked.readReg64 .x2 + BitVec.ofNat 64 i =
      input + BitVec.ofNat 64 (start + i) := by
    rw [keepReg, entry.pointer, BitVec.add_assoc, ← BitVec.ofNat_add]
  have readByte (i : Nat) (hi : i < 136) :
      checked.mem.canRead (checked.sp + 200#64 + BitVec.ofNat 64 i) 1 = true := by
    let slot := 25 + i / 8
    let k := i % 8
    have slotFit : slot < 50 := by dsimp [slot]; omega
    have bitFit : k < 8 := Nat.mod_lt _ (by decide)
    have atByte : wordAddress frame slot + BitVec.ofNat 64 k = frame + 200#64 + BitVec.ofNat 64 i := by
      simp only [wordAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      dsimp [slot, k]
      omega
    rw [memory, stack, ← atByte]
    have safe := entry.access.readable slot slotFit
    rw [entry.stack] at safe
    interval_cases k <;>
      simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        Bool.and_eq_true, Bool.and_true, BitVec.add_assoc, BitVec.add_zero] at safe ⊢ <;>
      tauto
  have writeByte (i : Nat) (hi : i < 136) :
      checked.mem.canWrite (checked.sp + 200#64 + BitVec.ofNat 64 i) 1 = true := by
    let slot := 25 + i / 8
    let k := i % 8
    have atByte : wordAddress frame slot + BitVec.ofNat 64 k = frame + 200#64 + BitVec.ofNat 64 i := by
      simp only [wordAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      dsimp [slot, k]
      omega
    rw [memory, stack, ← atByte]
    have safe := entry.access.writable slot (by dsimp [slot]; omega)
    rw [entry.stack] at safe
    have allowed := (allPerm_true_iff cpu.mem (fun p => p.w && !p.x) _ 8).mp safe k (Nat.mod_lt _ (by decide))
    apply (allPerm_true_iff cpu.mem (fun p => p.w && !p.x) _ 1).mpr
    intro j bound
    have zero : j = 0 := by omega
    subst j
    simpa using allowed
  have inputReady : TailEntry base checked message := by
    refine ⟨atTail, (keepReg _).trans length, entry.access.rebase (stack.trans entry.stack.symm) memory, ?_, ?_, ?_,
      writeByte, readByte⟩
    · intro i hi
      rw [addr, memory]
      exact entry.bytes _ (by omega)
    · intro i hi
      rw [addr, memory]
      exact entry.readable _ _ (by omega)
    · intro i hi
      rw [addr, stack]
      exact scratch_distance (entry.inputOutside _ (by omega))
  let padded := runRoundCode (tailCode remaining) checked
  obtain ⟨pad, _⟩ := prepare_tail checked message inputReady status
  have paddedStack : padded.sp = frame := pad.stack.trans stack
  have outside (p : Address) (apart : OutsideFrameWords frame p) : padded.mem.cells p = cpu.mem.cells p := by
    rw [← memory]
    exact pad.outside p (by rw [stack]; exact scratch_distance apart)
  have access : RoundAccess padded := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Arm64.State.spAligned, paddedStack, entry.stack] using entry.access.aligned
    · intro i hi
      rw [pad.stack]
      exact pad.reads _ _ (inputReady.access.readable i hi)
    · intro i hi
      rw [pad.stack, pad.writes]
      exact inputReady.access.writable i hi
  have source : padded.readReg64 .x2 = frame + 200#64 := pad.source.trans (congrArg (· + 200#64) stack)
  have block : BlockEntry base padded (finalLane message) := by
    refine ⟨pad.pc, access, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have shift : wordAddress (frame + 200#64) i = wordAddress frame (25 + i) := by
        simp [wordAddress, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
      rw [source, shift, ← paddedStack]
      exact access.readable _ (by omega)
    · rw [pad.source]
      exact pad.words
    · intro i hi k
      rw [source, paddedStack, wordAddress, BitVec.add_assoc, ← BitVec.ofNat_add,
        show (200#64 : Address) = BitVec.ofNat 64 200 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
        address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := k.isLt; omega)]
      omega
    · intro i
      rw [canRead_cells_eq padded.mem cpu.mem _ _ (fun k inside => outside _ (entry.tableOutside i ⟨k, inside⟩))]
      exact entry.tableRead i
    · intro i
      rw [← entry.table i]
      exact read64_eq_of_cells _ (fun k => outside _ (entry.tableOutside i k))
    · rw [paddedStack]; exact entry.tableOutside
  have tailReady := keccakTailReady tailRun inputReady status paint
    (replayWritten known (guards.map observationAccesses)) (by
      intro i fit
      rw [addr]
      intro marked
      exact eager_after_replay (sourceKnown (start + i) (by omega) marked))
  simp only [List.map_append, replayReady_append]
  refine ⟨keccakReadyNoReads (keccakGuardReads guardRun), tailReady.1,
    keccakBlockReady blockRun identified block (pad.status.trans status) paint _ ?_ ?_ ?_⟩
  · intro k fit
    rw [paddedStack]
    exact eager_after_replay (eager_after_replay (lanes k fit))
  · intro k fit _
    rw [source, ← stack]
    exact tailReady.2 k fit
  · intro i fit a read marked
    exact eager_after_replay (eager_after_replay (constants i fit a read marked))

end Discv5.ENRDecode.ARM64
