import ImportedProofs.Discv5HashARM64.Schedule
import Requirements.Discv5HashARM64

namespace Discv5.Hash.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region CallAccess)
open Discv5.ARM64.SHA256 (sha_linked_scheduled)

theorem completed_concurrent {base copy sha keccak : Address} {calls : CallWords}
    {s out : State} {seen : CallTrace} (entry : Entry base copy sha keccak calls s)
    (done : Completed base copy sha keccak calls s out seen) :
    ∃ copied after, Discv5.Copy.ARM64.Completed (copyState s copy) copied seen.copied ∧
      CopyInterleaving (copyState s copy) copied seen.copied ∧
      ObservedSteps (program base calls) (digestChild s copied sha keccak) seen.digest after ∧
      (if selector s = 0#64 then ShaInterleaving sha s (digestChild s copied sha keccak) seen.digest
        else KeccakInterleaving keccak s (digestChild s copied sha keccak) after seen.digest) := by
  obtain ⟨copied, after, _, copiedOk, _, imported, _⟩ := (done.result entry).phases
  let child := digestChild s copied sha keccak
  have args := copy_return_registers entry.raw copiedOk
  have addr := (digest_child_registers args sha keccak).2.2.2.1
  refine ⟨copied, after, copiedOk,
    _root_.ARM64.discv5_copy.equal.concurrency _ _ _ (copy_entry entry.raw) copiedOk, ?_, ?_⟩
  · cases imported with
    | sha256 choose linked =>
      have ⟨prepared, loaded⟩ := sha_entry (keccak := keccak) entry.raw (entry.shaResources choose) copiedOk choose
      exact observed_sha prepared loaded linked
    | keccak256 choose linked =>
      obtain ⟨body, binary, run, _⟩ := linked.native
      have prepared := (keccak_entry (sha := sha) entry.raw entry.keccakResources copiedOk choose).1
      obtain ⟨resources, separate⟩ := actual_call_entry prepared
      obtain ⟨_, _, _, _, _, _, path⟩ :=
        Crypto.Keccak256.ARM64.decoded_call_matches binary _ (message s) resources separate
      exact keccak_observed run path.permitted
  · cases imported with
    | sha256 choose linked =>
      rw [if_pos choose]
      intro environment tick
      have ⟨prepared, loaded⟩ := sha_entry (keccak := keccak) entry.raw (entry.shaResources choose) copiedOk choose
      obtain ⟨actual, path, ran, race, _, _, abi, digest⟩ :=
        sha_linked_scheduled sha child after (message s) 328 0#32 seen.digest prepared loaded linked environment tick
      refine ⟨actual, path, ran, race, abi, ?_⟩
      unfold resultDigest
      change child.readReg64 .x1 = digestAddress s at addr
      rw [← addr]
      simpa [reference, choose, message] using digest
    | keccak256 choose linked =>
      rw [if_neg choose]
      intro environment tick fpcr
      have ⟨prepared, loaded⟩ := keccak_entry (sha := sha) entry.raw entry.keccakResources copiedOk choose
      have outside := keccak_return_unborrowed (sha := sha) entry.raw copiedOk
        (copy_resume_at entry.raw copiedOk) entry.wrapperSeparate entry.wrapperDigest entry.wrapperKeccak choose
      obtain ⟨actual, path, abi, cells, _⟩ := linked_keccak_scheduled prepared loaded outside linked environment tick fpcr
      refine ⟨actual, path, abi, modeled_abi_of_projection child child after actual rfl abi linked.abi, ?_⟩
      have sameOutput : memoryBytes32 actual.mem (digestAddress s) = memoryBytes32 after.mem (digestAddress s) := by
        apply Vector.ext
        intro i fit
        simp only [memoryBytes32, Vector.getElem_ofFn]
        apply read8_of_cell
        symm
        apply cells
        right
        left
        change (⟨child.readReg64 .x1, 32⟩ : Region).Contains (digestAddress s + BitVec.ofNat 64 i)
        change child.readReg64 .x1 = digestAddress s at addr
        rw [addr]
        exact caller_region_contains_offset (digestRegion s) entry.keccakResources.digestValid i fit
      unfold resultDigest
      rw [sameOutput, ← addr]
      simpa [reference, choose, message] using linked.digest

theorem completed_scheduled {base copy sha keccak : Address} {calls : CallWords}
    {s out : State} {seen : CallTrace} (entry : Entry base copy sha keccak calls s)
    (done : Completed base copy sha keccak calls s out seen) :
    WholeInterleaving base copy sha keccak calls s out seen := by
  intro environment tick actual cpu memory
  let scope := wrapperScope base copy sha keccak s
  have checked := done.result entry
  obtain ⟨copied, after, entered, copyDone, dispatched, imported, restored⟩ := checked.phases
  have ⟨hashed, status⟩ : ObservedSteps (program base calls) (digestChild s copied sha keccak) seen.digest after ∧
      after.status = .Running := by
    cases imported with
    | sha256 choose linked =>
      have ⟨prepared, loaded⟩ := sha_entry (keccak := keccak) entry.raw (entry.shaResources choose) copyDone choose
      exact ⟨observed_sha prepared loaded linked, linked.running⟩
    | keccak256 choose linked =>
      obtain ⟨body, binary, run, _⟩ := linked.native
      have prepared := (keccak_entry (sha := sha) entry.raw entry.keccakResources copyDone choose).1
      obtain ⟨res, separate⟩ := actual_call_entry prepared
      obtain ⟨_, _, _, _, _, _, path⟩ :=
        Crypto.Keccak256.ARM64.decoded_call_matches binary _ (message s) res separate
      exact ⟨keccak_observed run path.permitted, linked.running⟩
  have allowed := (_root_.ARM64.discv5_copy.equal.effects _ _ _ (copy_entry entry.raw) copyDone).2
  obtain ⟨copyEvents, copyPath, copyEq⟩ :=
    copy_fetchedPath (base := base) (calls := calls) copyDone.1 allowed copyDone.2.2
  let events := seen.entered ++ copyEvents ++ seen.dispatched ++ seen.digest ++ seen.returned
  have fetched : FetchedPath (program base calls) s events out :=
    ((((entered.fetchedPath entry.raw.running).append copyPath).append
      (dispatched.fetchedPath (hashed.fetchedPath status).live)).append
      (hashed.fetchedPath status)).append (restored.fetchedPath checked.result.running)
  have eventEq : events.map observedAccessEvent = seen.accesses := by
    simp only [events, CallTrace.accesses, List.map_append, copyEq]
  have grants (e : InstructionObservation) (h : e ∈ events) : CallAccess scope (observedAccessEvent e) := by
    apply memory_accesses entry done
    rw [← eventEq]
    exact List.mem_map_of_mem h
  obtain ⟨actualOut, scheduled, registers, cells⟩ := fetched.scheduled environment grants tick actual cpu memory
  refine ⟨actualOut, copyEvents, scheduled, copyEq, registers, cells, ?_⟩
  unfold resultDigest
  rw [← checked.result.digest]
  apply Vector.ext
  intro i fit
  simp only [memoryBytes32, Vector.getElem_ofFn]
  symm
  apply read8_of_cell
  apply cells
  right
  right
  exact caller_region_contains_offset (digestRegion s) entry.keccakResources.digestValid i fit

theorem status_reference (s : State) : (reference (selector s) (input s)).1 = 0 := by
  by_cases choose : selector s = 0#64 <;> simp [reference, choose, Crypto.Reference.sha256, Crypto.Reference.keccak256]

end Discv5.Hash.ARM64

namespace ARM64.discv5_hash

open Discv5.Hash.ARM64
open Crypto.ARM64.Imported

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro _ _ _ _ _ s _ _ entry done
    rw [status_reference s]
    exact ⟨(done.result entry).result.status, (done.result entry).result.digest⟩
  · intro _ _ _ _ _ _ _ _ entry done
    exact ⟨(done.result entry).result.returnAddress, (done.result entry).result.abi⟩
  · intro _ _ _ _ _ _ _ _ entry done
    exact ⟨memory_accesses entry done, (done.result entry).result.footprint⟩
  · intro _ _ _ _ _ _ entry
    obtain ⟨out, seen, ran⟩ := traced entry 0#32
    exact ⟨out, seen, traced_completed entry ran, ran.result.running, ran.result.returnAddress, traced_bounded entry ran⟩
  · intro _ _ _ _ _ _ _ _ entry done
    exact ⟨trace_race_free entry done, completed_scheduled entry done, completed_concurrent entry done⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ left right same ranA ranB
    exact trace_public left right same (ranA.result left) (ranB.result right)
  · intro _ _ _ _ _ _ _ _ _ _ _ left right sameSelector sameBytes ranA ranB
    rw [(ranA.result left).result.digest, (ranB.result right).result.digest, sameSelector, sameBytes]
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ left right same ranA ranB
    rw [trace_public left right same (ranA.result left) (ranB.result right)]
  · intro _ _ _ _ _ _ _ _ entry done
    exact ⟨(done.result entry).result.fetched, fun event present =>
      (memory_accesses entry done event present).2.2⟩

end ARM64.discv5_hash
