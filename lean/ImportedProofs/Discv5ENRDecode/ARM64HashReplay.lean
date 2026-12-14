import ImportedProofs.Discv5ENRDecode.ARM64HashWrapperReplay
import ImportedProofs.Discv5ENRDecode.ARM64CopyReplay
import ImportedProofs.Discv5ENRDecode.ARM64KeccakCallAccess
import ImportedProofs.Discv5ENRDecode.ARM64HashCopyPublication
import ImportedProofs.Discv5HashARM64.Trace

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Hash (reference)
open Discv5.Hash.ARM64
open Crypto.Keccak256 (wordAddress)
open EthLib.Cryptography.Hash.Keccak (ROUNDS)
open Crypto.Keccak256.ARM64 (decoded_call_matches payloadStart)

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

/-- Both decoder hash calls explicitly select Keccak. Keep the actual
    relocated SHA branch in the image, without granting execution of the
    unused SHA constant table to the decoder's logical memory view. -/
structure KeccakWrapperEntry (base copy sha keccak : BitVec 64) (calls : CallWords)
    (initial : State) : Prop where
  raw : RawCopyEntry base copy calls initial
  keccakResources : KeccakResources keccak initial
  relocations : DigestRelocations base sha keccak calls
  wrapperKeccak : (keccakImage keccak).Disjoint ⟨base, 132⟩
  wrapperSeparate : (⟨base, 132⟩ : Crypto.Baseline.Region).Disjoint (stackOwned initial)
  wrapperDigest : (digestRegion initial).Disjoint ⟨base, 132⟩

private theorem tracedKeccak {base copy sha keccak : BitVec 64} {calls : CallWords} {s : State}
    (entry : KeccakWrapperEntry base copy sha keccak calls s) (chosen : selector s ≠ 0#64) (fpcr : BitVec 32) :
    ∃ out seen, TracedResult base copy sha keccak calls s out fpcr seen := by
  have enter : ObservedSteps (Discv5.Hash.ARM64.program base calls) s
      (enterTrace base copy s) (copyState s copy) := by
    simpa only [enterTrace, entry.raw.atBase] using observed_copy_entry entry.raw
  obtain ⟨copied, copyEvents, after, events, out, done, imported, returned, ran, pc, _, live,
      abi, status, digest, outside⟩ :=
    keccak_branch_result entry.raw entry.keccakResources entry.relocations entry.wrapperSeparate
      entry.wrapperDigest entry.wrapperKeccak chosen
  have resume := copy_resume_at entry.raw done
  have dispatch := observed_digest_entry (copy_return_registers entry.raw done) resume
    (wrapper_after_copy entry.raw done entry.wrapperSeparate) done.2.2 entry.relocations
  refine ⟨out, ⟨enterTrace base copy s, copyEvents, dispatchTrace base sha keccak s, events, exitTrace base s⟩,
    ⟨ran, pc, live, status, abi, digest, outside⟩, rfl, rfl, rfl,
    copied, after, enter, done, ?_, .keccak256 chosen imported, ?_⟩
  · simpa only [dispatchTrace, resume] using dispatch
  · simpa only [exitTrace, if_neg chosen] using returned

def hashObservationAccesses (seen : CallTrace) : List Rlp.Baseline.Event :=
  seen.entered.map observationAccesses ++
    (seen.copied.map copyObservationAccesses ++
    (seen.dispatched.map observationAccesses ++
    (seen.digest.map observationAccesses ++ seen.returned.map observationAccesses)))

private theorem ready_from_initial {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    {trace : List Rlp.Baseline.Event}
    (reads : ∀ e ∈ trace, ∀ a ∈ e.reads, paint a = true → known a) :
    ReplayReady paint known trace := by
  induction trace generalizing known with
  | nil => trivial
  | cons event tail ih =>
      exact ⟨reads event List.mem_cons_self, ih (fun e taken a used tagged =>
        .inl (reads e (List.mem_cons_of_mem event taken) a used tagged))⟩

private theorem hashEnter_ready (base copy : BitVec 64) (s : State) (paint : BitVec 64 → Bool)
    (known : BitVec 64 → Prop) :
    ReplayReady paint known ((enterTrace base copy s).map observationAccesses) := by
  simp [enterTrace, prefixTrace, saveTrace, prepareTrace, observation, linear, pairAccess,
    observationAccesses, ReplayReady]

private theorem hashDispatch_ready (base sha keccak : BitVec 64) (s : State) (paint : BitVec 64 → Bool)
    (known : BitVec 64 → Prop) :
    ReplayReady paint known ((dispatchTrace base sha keccak s).map observationAccesses) := by
  simp [dispatchTrace, selectorTrace, observationAccesses, observation, linear, ReplayReady]

private theorem hashCopy_ready {base copy sha keccak : BitVec 64} {calls : CallWords} {s copied : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (entry : KeccakWrapperEntry base copy sha keccak calls s)
    (done : Discv5.Copy.ARM64.Completed (copyState s copy) copied events)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (source : ∀ a, (sourceRegion s).Contains a → paint a = true → known a) :
    ReplayReady paint known (events.map copyObservationAccesses) := by
  apply ready_from_initial
  intro event present a read tagged
  obtain ⟨e, seen, rfl⟩ := List.mem_map.mp present
  have granted := (_root_.ARM64.discv5_copy.equal.memorySafety _ _ _ (copy_entry entry.raw) done).1 e seen
  cases access : e.read with
  | none => simp [copyObservationAccesses, copyBytes, access] at read
  | some lane =>
      rcases lane with ⟨address, width⟩
      change a ∈ copyBytes e.read at read
      rw [access] at read
      obtain ⟨i, fit, rfl⟩ := List.mem_map.mp read
      have bounded := granted.2.2.1 address width access i (List.mem_range.mp fit)
      apply source _ _ tagged
      have region : Crypto.Baseline.Region.mk (Discv5.Copy.ARM64.source (copyState s copy))
          (Discv5.Copy.ARM64.size (copyState s copy)) = sourceRegion s := rfl
      rw [← region]
      exact region_of_within _ (region.symm ▸ entry.raw.sourceValid) bounded.1

private theorem hashReturn_written (base copy : BitVec 64) (s : State) (chosen : selector s ≠ 0#64)
    (e : InstructionObservation) (present : e ∈ exitTrace base s) (a : BitVec 64)
    (read : a ∈ (observationAccesses e).reads) :
    ∃ earlier ∈ enterTrace base copy s, a ∈ (observationAccesses earlier).writes := by
  have spill : stackInputAddress s + 336#64 = s.sp - 96#64 := by
    unfold stackInputAddress
    bv_decide
  rw [exitTrace, if_neg chosen, returnTrace, spill] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  let saved (i : Fin 7) : InstructionObservation := (saveTrace base s.sp 96#64)[i.val]'i.isLt
  have earlier (i : Fin 7) : saved i ∈ enterTrace base copy s := by
    have member : saved i ∈ saveTrace base s.sp 96#64 := List.getElem_mem i.isLt
    simp only [enterTrace, prefixTrace, List.mem_append]
    exact .inl (.inl (.inl member))
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (List.not_mem_nil read)
  · exact ⟨saved 6, earlier 6, read⟩
  · exact ⟨saved 5, earlier 5, read⟩
  · exact ⟨saved 4, earlier 4, read⟩
  · exact ⟨saved 3, earlier 3, read⟩
  · exact ⟨saved 2, earlier 2, read⟩
  · exact ⟨saved 0, earlier 0, read⟩
  · exact False.elim (List.not_mem_nil read)

theorem hashReadyFromDigest {base copy sha keccak : BitVec 64} {calls : CallWords} {s final : State}
    {fpcr : BitVec 32} {trace : CallTrace} (entry : KeccakWrapperEntry base copy sha keccak calls s)
    (run : TracedResult base copy sha keccak calls s final fpcr trace) (selected : selector s ≠ 0#64)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (source : ∀ a, (sourceRegion s).Contains a → paint a = true → known a)
    (digest : ReplayReady paint
      (replayWritten (replayWritten (replayWritten known (trace.entered.map observationAccesses))
        (trace.copied.map copyObservationAccesses)) (trace.dispatched.map observationAccesses))
      (trace.digest.map observationAccesses)) :
    ReplayReady paint known (hashObservationAccesses trace) := by
  obtain ⟨copied, _, _, copyDone, _, _, _⟩ := run.phases
  unfold hashObservationAccesses
  simp only [replayReady_append]
  refine ⟨run.enteredSpec ▸ hashEnter_ready base copy s paint known,
    hashCopy_ready entry copyDone paint _ (fun a inside marked =>
      eager_after_replay (source a inside marked)), ?_, digest, ?_⟩
  · rw [run.dispatchSpec]
    exact hashDispatch_ready base sha keccak s paint _
  · apply ready_from_initial
    intro e present a read _
    obtain ⟨r, seen, rfl⟩ := List.mem_map.mp present
    rw [run.returnSpec] at seen
    obtain ⟨earlier, observed, wrote⟩ := hashReturn_written base copy s selected r seen a read
    apply eager_after_replay
    apply eager_after_replay
    apply eager_after_replay
    apply replayWritten_iff.mpr
    exact .inr ⟨observationAccesses earlier, List.mem_map_of_mem (run.enteredSpec.symm ▸ observed), wrote⟩

private theorem hashHeaderPublished (base copy : BitVec 64) (s : State) (k : Nat) (fits : k < 16) :
    ∃ event ∈ enterTrace base copy s,
      stackInputAddress s + 8#64 + BitVec.ofNat 64 k ∈ (observationAccesses event).writes := by
  let headerPC := base + 32#64
  let header := stackInputAddress s
  have store (i : Fin 10) : (prepareTrace headerPC header)[i.val]'i.isLt ∈ enterTrace base copy s := by
    unfold enterTrace prefixTrace
    exact List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem i.isLt))
  by_cases first : k < 8
  · refine ⟨_, store 5, ?_⟩
    change header + 8#64 + BitVec.ofNat 64 k ∈
      (List.range 8).map (fun j => header + 8#64 + BitVec.ofNat 64 j)
    exact List.mem_map_of_mem (List.mem_range.mpr first)
  · refine ⟨_, store 6, ?_⟩
    change header + 8#64 + BitVec.ofNat 64 k ∈
      (List.range 8).map (fun j => header + 16#64 + BitVec.ofNat 64 j)
    apply List.mem_map.mpr
    refine ⟨k - 8, List.mem_range.mpr (by omega), ?_⟩
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    omega

theorem hashDigestReady {base copy sha keccak : BitVec 64} {calls : CallWords} {s out : State}
    {fpcr : BitVec 32} {trace : CallTrace} (entry : KeccakWrapperEntry base copy sha keccak calls s)
    (run : TracedResult base copy sha keccak calls s out fpcr trace) (chosen : selector s ≠ 0#64)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (paintOwned : ∀ a, ¬ (stackOwned s).Contains a → ¬ (digestRegion s).Contains a → paint a = false) :
    ReplayReady paint
      (replayWritten (replayWritten (replayWritten known (trace.entered.map observationAccesses))
        (trace.copied.map copyObservationAccesses)) (trace.dispatched.map observationAccesses))
      (trace.digest.map observationAccesses) ∧
    ∀ i < 32, replayWritten
      (replayWritten (replayWritten (replayWritten known (trace.entered.map observationAccesses))
        (trace.copied.map copyObservationAccesses)) (trace.dispatched.map observationAccesses))
      (trace.digest.map observationAccesses) (digestAddress s + BitVec.ofNat 64 i) := by
  obtain ⟨copied, _, _, copyDone, _, digest, _⟩ := run.phases
  cases digest with
  | sha256 selected _ => exact False.elim (chosen selected)
  | keccak256 selected digest =>
      obtain ⟨round, identified, machine, _⟩ := digest.native
      obtain ⟨entryChild, _⟩ := keccak_entry (sha := sha) entry.raw entry.keccakResources copyDone selected
      obtain ⟨access, _⟩ := actual_call_entry entryChild
      obtain ⟨_, _, childHeader, childDigest, _, _⟩ :=
        digest_child_registers (copy_return_registers entry.raw copyDone) sha keccak
      rw [← childDigest]
      refine keccakCallReady machine identified access paint _ ?_ ?_ ?_
      · intro k fits _
        rw [childHeader]
        obtain ⟨event, included, stored⟩ := hashHeaderPublished base copy s k fits
        exact eager_after_replay (eager_after_replay (replayWritten_iff.mpr
          (.inr ⟨observationAccesses event, List.mem_map_of_mem (run.enteredSpec.symm ▸ included), stored⟩)))
      · intro k fits _
        change k < (input s).size at fits
        rw [input, rawInput_size] at fits
        have address : payloadStart (digestChild s copied sha keccak) (message s) = stackPayloadAddress s := by
          simp only [payloadStart, childHeader, message, Discv5.Hash.stackInput, stackPayloadAddress]
        rw [address]
        obtain ⟨event, included, stored⟩ := hashCopyPublishes entry.raw copyDone k fits
        exact eager_after_replay (replayWritten_iff.mpr
          (.inr ⟨copyObservationAccesses event, List.mem_map_of_mem included, stored⟩))
      · intro i inside a inWord marked
        obtain ⟨offset, listed, rfl⟩ := List.mem_map.mp inWord
        obtain ⟨k, fit, rfl⟩ := List.mem_map.mp listed
        have small := List.mem_range.mp fit
        have addr : wordAddress (keccak + 0x5c0#64) i + (0 + BitVec.ofNat 64 k) =
            keccak + BitVec.ofNat 64 (0x5c0 + 8 * i + k) := by
          change wordAddress (keccak + 0x5c0#64) i + (0#64 + BitVec.ofNat 64 k) = _
          rw [BitVec.zero_add, wordAddress, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
            Nat.add_assoc]
        have image : (keccakImage keccak).Contains
            (wordAddress (keccak + 0x5c0#64) i + (0 + BitVec.ofNat 64 k)) := by
          rw [addr]
          exact caller_region_contains_offset _ entry.keccakResources.imageValid _ (by
            change 0x5c0 + 8 * i + k < 0x5c0 + 8 * ROUNDS
            omega)
        have noStack : ¬ (stackOwned s).Contains _ :=
          fun inStack => entry.keccakResources.imageSeparate _ ⟨image, inStack⟩
        have noDigest : ¬ (digestRegion s).Contains _ :=
          fun inDigest => entry.keccakResources.digestImage _ ⟨inDigest, image⟩
        exact False.elim (Bool.false_ne_true ((paintOwned _ noStack noDigest).symm.trans marked))

structure ReplayedHash (base copy sha keccak : BitVec 64) (calls : CallWords)
    (s out : State) (trace : CallTrace) : Prop where
  serial : SerialResult base calls s out
  permissions : ∀ a, out.mem.perm a = s.mem.perm a
  published : ∀ i < 32, out.mem.isLazyFree (digestAddress s + BitVec.ofNat 64 i) = false
  phases : ∃ entered copied child after code,
    ObservedSteps (program base calls) s trace.entered entered ∧
    Discv5.Copy.ARM64.Completed entered copied trace.copied ∧
    ObservedSteps (program base calls) copied trace.dispatched child ∧
    Crypto.Keccak256.ARM64.Execution keccak child code trace.digest after ∧
    ObservedSteps (program base calls) after trace.returned out

private theorem hash_input_eager (s : State) (paint : BitVec 64 → Bool) :
    input (s.setMem (eagerOn paint s.mem)) = input s := by
  have source : (s.setMem (eagerOn paint s.mem)).readReg64 .x0 = s.readReg64 .x0 := rfl
  simp [input, rawInput, source]; rfl

private theorem copyUntil {base link : BitVec 64} {before out : State}
    {seen : List Discv5.Copy.ARM64.Observation} (path : Discv5.Copy.ARM64.Replay base link before seen out) :
    StepsUntil (Discv5.Copy.ARM64.program base) (fun state => state.pc = link) before out := by
  induction path with
  | done => exact .refl _
  | next live earlier fetch _ ih => exact .step earlier (.exec live fetch) ih

/-- Only the Keccak-selected wrapper calls are reachable from ENR decoding.
Reconstruct all five phases on original memory, including the ABI result and
the exact supplier observations used by the temporal access proof. -/
theorem replayHashCall {base copy sha keccak : BitVec 64} {calls : CallWords} {s : State}
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (clean : ∀ a, known a → s.mem.isLazyFree a = false)
    (unpainted : ∀ a, ¬ (stackOwned s).Contains a → ¬ (digestRegion s).Contains a → paint a = false)
    (entry : KeccakWrapperEntry base copy sha keccak calls (s.setMem (eagerOn paint s.mem)))
    (chosen : selector s ≠ 0#64) (fpcr : BitVec 32)
    (source : ∀ a, (sourceRegion s).Contains a → paint a = true → known a) :
    ∃ out trace, ReplayedHash base copy sha keccak calls s out trace := by
  let ghost := s.setMem (eagerOn paint s.mem)
  obtain ⟨finish, trace, original⟩ := tracedKeccak entry chosen fpcr
  have ghostPaint : ∀ a, ¬ (stackOwned ghost).Contains a → ¬ (digestRegion ghost).Contains a →
      paint a = false := unpainted
  obtain ⟨digestReady, published⟩ := hashDigestReady entry original chosen paint known ghostPaint
  have ready := hashReadyFromDigest entry original chosen paint known source digestReady
  unfold hashObservationAccesses at ready
  simp only [replayReady_append] at ready
  obtain ⟨copied, after, welcome, copyDone, dispatch, digest, returned⟩ := original.phases
  change Discv5.Copy.ARM64.Completed (copyState ghost copy) copied trace.copied at copyDone
  have copyClass : ∀ event ∈ trace.copied, event.instruction ∈ Discv5.Copy.ARM64.instructions :=
    ((_root_.ARM64.discv5_copy.equal.effects _ _ _
      (copy_entry entry.raw) copyDone).2)
  have enterLive : (copyState ghost copy).status = .Running := entry.raw.running
  obtain ⟨realEntered, first, enterEq, perm1, afterFirst⟩ :=
    replayHashWrapper welcome enterLive paint s known rfl clean ready.1
  obtain ⟨realCopied, second, copyEq, perm2, afterSecond⟩ :=
    replayCopyPath copyDone.1 copyClass copyDone.2.2 paint realEntered _ enterEq afterFirst ready.2.1
  have copyPC : (copyState ghost copy).pc = realEntered.pc := by
    have eq := congrArg State.pc enterEq
    exact eq
  have copyLink : (copyState ghost copy).readReg64 .lr = realEntered.readReg64 .lr :=
    by
      have eq := congrArg (·.readReg64 .lr) enterEq
      exact eq
  have copyReturn : realCopied.pc = realEntered.readReg64 .lr :=
    (congrArg State.pc copyEq).symm.trans (copyDone.2.1.trans copyLink)
  have copyLive : realCopied.status = .Running := (congrArg State.status copyEq).symm.trans copyDone.2.2
  have secondReal : Discv5.Copy.ARM64.Replay realEntered.pc (realEntered.readReg64 .lr)
      realEntered trace.copied realCopied := by
    rw [← copyPC, ← copyLink]
    exact second
  have actualCopy : Discv5.Copy.ARM64.Completed realEntered realCopied trace.copied :=
    ⟨secondReal, copyReturn, copyLive⟩
  cases digest with
  | sha256 selected _ => exact False.elim (chosen selected)
  | keccak256 selected digest =>
      obtain ⟨round, identified, machine, _⟩ := digest.native
      have childLive := machine.running_after
      obtain ⟨entryChild, _⟩ := keccak_entry (sha := sha) entry.raw entry.keccakResources copyDone selected
      obtain ⟨access, apart⟩ := actual_call_entry entryChild
      obtain ⟨_, _, _, _, _, _, codePath⟩ :=
        decoded_call_matches identified (digestChild ghost copied sha keccak) (message ghost) access apart
      obtain ⟨realChild, third, childEq, perm3, afterThird⟩ :=
        replayHashWrapper dispatch childLive paint realCopied _ copyEq afterSecond ready.2.2.1
      obtain ⟨realAfter, fourth, afterEq, perm4, afterFourth⟩ :=
        replayKeccakPath machine codePath.permitted paint realChild _ childEq afterThird ready.2.2.2.1
      obtain ⟨out, fifth, outEq, perm5, afterFifth⟩ :=
        replayHashWrapper returned original.result.running paint realAfter _ afterEq afterFourth ready.2.2.2.2
      have middle : Steps (program base calls) realEntered realCopied := copy_steps (copyUntil secondReal)
      have ran := steps_join first.erase
        (steps_join middle (steps_join third.erase (steps_join (keccak_steps fourth) fifth.erase)))
      have checked := original.result
      rw [outEq] at checked
      have abi : ModeledCPUABI s out :=
        ⟨checked.abi.nonvolatile, checked.abi.stack, checked.abi.vectors, checked.abi.fpsr, checked.abi.threadPointer⟩
      refine ⟨out, trace, ⟨⟨ran, checked.returnAddress, checked.running, checked.status, abi, ?_, ?_⟩,
        fun a => (perm5 a).trans ((perm4 a).trans ((perm3 a).trans ((perm2 a).trans (perm1 a)))),
        fun i hi => afterFifth _ (eager_after_replay (published i hi)),
        realEntered, realCopied, realChild, realAfter, _, first, actualCopy, third, fourth, fifth⟩⟩
      · have hash := checked.digest
        change memoryBytes32 (eagerOn paint out.mem) (digestAddress s) =
          (reference (selector s) (input (s.setMem (eagerOn paint s.mem)))).2.map UInt8.toBitVec at hash
        simpa [memoryBytes32, hash_input_eager] using hash
      · intro a onStack onDigest
        have same := checked.footprint a onStack onDigest
        change (eagerOn paint out.mem).cells a = (eagerOn paint s.mem).cells a at same
        simpa only [eagerOn_cells (.inl (unpainted a onStack onDigest))] using same

structure HashCallGrants (base copy sha keccak : BitVec 64) (calls : CallWords) (s : State) : Prop where
  selected : selector s ≠ 0#64
  resources : ∃ (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop),
    (∀ a, known a → s.mem.isLazyFree a = false) ∧
    (∀ a, ¬ (stackOwned s).Contains a → ¬ (digestRegion s).Contains a → paint a = false) ∧
    KeccakWrapperEntry base copy sha keccak calls (s.setMem (eagerOn paint s.mem)) ∧
    (∀ a, (sourceRegion s).Contains a → paint a = true → known a)

end Discv5.ENRDecode.ARM64
