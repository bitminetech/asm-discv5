import ImportedProofs.Discv5ENRDecode.ARM64KeccakTableAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open EthLib.Cryptography.Hash.Keccak (ROUNDS RC)
open Crypto.Keccak256 (wordAddress)
open Crypto.Keccak256.ARM64
  (Execution PermutationEntry TableAccess runRoundCode roundCode permutationCode finishRound
    native_round round_length finish_round)

private theorem runAppend (a b : List Instr) (s : State) :
    runRoundCode (a ++ b) s = runRoundCode b (runRoundCode a s) := by
  simp only [runRoundCode, List.foldl_append]

private theorem latchReads {base : BitVec 64} {s out : State} {events : List InstructionObservation}
    (execution : Execution base s finishRound events out) :
    ∀ event ∈ events, (observationAccesses event).reads = [] := by
  unfold finishRound at execution
  cases execution with
  | step _ _ execution =>
    cases execution with
    | step _ _ execution =>
      cases execution
      simp [observationAccesses, instructionObservation, dataAccesses]

theorem keccakReadyWithReads {events : List InstructionObservation}
    {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (readable : ∀ e ∈ events, ∀ a ∈ (observationAccesses e).reads, paint a = true → known a) :
    ReplayReady paint known (events.map observationAccesses) := by
  induction events generalizing known with
  | nil => trivial
  | cons head tail ih =>
      exact ⟨readable head List.mem_cons_self, ih (fun e member a reads marked =>
        .inl (readable e (List.mem_cons_of_mem _ member) a reads marked))⟩

theorem keccakPermutationReady {base table : BitVec 64} {s out : State} {code : List Instr}
    {events : List InstructionObservation} {remaining index : Nat}
    (path : Execution base s (permutationCode code remaining) events out)
    (identified : roundCode = some code) (limit : index + remaining ≤ ROUNDS)
    (entry : PermutationEntry base table s index remaining)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (lanes : ∀ off ∈ keccakFrameSpan 0 200, known (s.sp + off))
    (constants : ∀ i < ROUNDS, ∀ a ∈ (keccakFrameSpan 0 8).map (wordAddress table i + ·),
      paint a = true → known a) :
    ReplayReady paint known (events.map observationAccesses) := by
  induction remaining generalizing index s events known with
  | zero =>
      cases path
      trivial
  | succ remaining ih =>
      have valid : index < ROUNDS := by omega
      let i : Fin ROUNDS := ⟨index, valid⟩
      have ready : TableAccess s RC[i] := by
        refine ⟨?_, ?_, ?_⟩ <;> rw [entry.pointer]
        · exact entry.tableReadable i
        · exact entry.tableValue i
        · exact entry.tableOutside i
      obtain ⟨actual, body, frame, count, advance, _, _⟩ := native_round s i entry.access ready
      have same := Option.some.inj (body.symm.trans identified)
      subst actual
      unfold permutationCode at path
      obtain ⟨first, rest, rfl, roundAndLatch, future⟩ := splitKeccakExecution path
      obtain ⟨round, latch, rfl, roundRun, latchRun⟩ := splitKeccakExecution roundAndLatch
      rw [runAppend] at future
      have length := round_length
      rw [identified] at length
      change code.length = 299 at length
      let mid := runRoundCode code s
      let next := runRoundCode finishRound mid
      have atLatch : mid.pc = base + 0x594#64 := by
        rw [show mid.pc = (runRoundCode code s).pc from rfl, frame.pc, entry.pc,
          if_neg (Nat.succ_ne_zero _), length, BitVec.add_assoc]
        rfl
      obtain ⟨pc, sp, _, memory, timer, pointer, _⟩ :=
        finish_round mid base remaining atLatch (count.trans entry.counter) (by omega)
      have stable : next.sp = s.sp := sp.trans frame.stack
      have cells (j : Fin ROUNDS) (k : Fin 8) :
          next.mem.cells (wordAddress table j.val + BitVec.ofNat 64 k.val) =
            s.mem.cells (wordAddress table j.val + BitVec.ofNat 64 k.val) := by
        change (runRoundCode finishRound mid).mem.cells _ = _
        rw [memory]
        exact frame.outside _ (entry.tableOutside j k)
      have later : PermutationEntry base table next (index + 1) remaining := by
        refine ⟨pc, ?_, timer, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
        · change (runRoundCode finishRound mid).readReg64 .x6 = _
          rw [pointer, advance, entry.pointer]
          simp [wordAddress, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
        · change (runRoundCode finishRound mid).spAligned = true
          simpa only [State.spAligned, sp] using frame.access.aligned
        · intro n bound
          change (runRoundCode finishRound mid).mem.canRead (wordAddress (runRoundCode finishRound mid).sp n) 8 = true
          rw [sp, memory]
          exact frame.access.readable n bound
        · intro n bound
          change (runRoundCode finishRound mid).mem.canWrite (wordAddress (runRoundCode finishRound mid).sp n) 8 = true
          rw [sp, memory]
          exact frame.access.writable n bound
        · intro j
          rw [canRead_cells_eq next.mem s.mem _ _ (fun k hv => cells j ⟨k, hv⟩)]
          exact entry.tableReadable j
        · intro j
          rw [Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ (cells j)]
          exact entry.tableValue j
        · intro j k
          rw [stable]
          exact entry.tableOutside j k
      rw [List.map_append, replayReady_append, List.map_append, replayReady_append]
      refine ⟨⟨keccakRoundReady roundRun identified paint known lanes ?_, ?_⟩, ?_⟩
      · intro pair present isTable a read marked
        have source := keccakRoundTableReads roundRun identified entry.access ready pair present isTable a read
        rw [entry.pointer] at source
        exact constants index valid a source marked
      · apply keccakReadyWithReads
        intro e included a reads _
        rw [latchReads latchRun e included] at reads
        exact nomatch reads
      · apply ih future (index := index + 1) (by omega) later
        · intro offset listed
          rw [stable]
          exact eager_after_replay (lanes offset listed)
        · intro j inside a read marked
          exact eager_after_replay (constants j inside a read marked)

end Discv5.ENRDecode.ARM64
