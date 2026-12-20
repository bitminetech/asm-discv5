import ImportedProofs.Discv5HashARM64.KeccakEntry

namespace Discv5.Hash.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region BorrowScope CallAccess)

def stationary (scope : BorrowScope) : BorrowEnvironment scope (fun _ => True) where
  advance := fun _ s => s
  event := fun _ _ => ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  cpu := fun _ _ => rfl
  cells := fun _ _ _ _ _ => rfl
  accesses := fun _ _ _ => ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem keccak_steps {base keccak : Address} {calls : CallWords} {s out : State}
    {instructions : List Instr} {seen : List InstructionObservation}
    (run : Crypto.Keccak256.ARM64.Execution keccak s instructions seen out) :
    Steps (program base calls) s out := by
  induction run with
  | nil => exact .refl _
  | @step cpu out instruction rest observed running fetched tail ih =>
    apply Steps.step _ ih
    have evaluate : (program base calls).evalInst instruction cpu = execInstWithSvc noSyscalls instruction cpu := by
      change execInstWithSvc (evalSvc noSyscalls) instruction cpu = _
      have same : evalSvc noSyscalls = noSyscalls := by
        funext state
        simp [evalSvc, noSyscalls, State.setStatus]
      rw [same]
    rw [← evaluate]
    apply Step.exec running
    have empty (p : Address) : (Crypto.Keccak256.ARM64.program keccak).externAt? p = none := rfl
    have noHooks (p : Address) : (program base calls).externAt? p = none := wrapper_no_hooks base p calls
    simpa only [Program.fetchMem, empty, noHooks] using fetched

theorem digest_child_link {s copied : State} {base sha keccak : Address}
    (args : CopyReturn s copied) (resume : copied.pc = base + 76#64) :
    (digestChild s copied sha keccak).readReg64 .lr =
      if selector s = 0#64 then base + 92#64 else base + 100#64 := by
  change (selectDigest copied).pc + 4#64 = _
  rw [select_pc args resume]
  by_cases zero : selector s = 0#64 <;>
    simp (config := {decide := true}) [digestSite, zero, BitVec.add_assoc]

theorem keccak_return_unborrowed {base target sha keccak : Address} {calls : CallWords}
    {s copied : State} {events : List Discv5.Copy.ARM64.Observation}
    (entry : RawCopyEntry base target calls s)
    (done : Discv5.Copy.ARM64.Completed (copyState s target) copied events)
    (resume : copied.pc = base + 76#64)
    (stackSeparate : (⟨base, 132⟩ : Region).Disjoint (stackOwned s))
    (digestSeparate : (digestRegion s).Disjoint ⟨base, 132⟩)
    (imageSeparate : (keccakImage keccak).Disjoint ⟨base, 132⟩)
    (selected : selector s ≠ 0#64) :
    let child := digestChild s copied sha keccak
    ¬(Crypto.Keccak256.ARM64.callMemory keccak child 328).scope.protected (child.readReg64 .lr) := by
  have args := copy_return_registers entry done
  have linked := digest_child_link (sha := sha) (keccak := keccak) args resume
  rw [if_neg selected] at linked
  have ⟨_, sp, x0, x1, _, _⟩ := digest_child_registers args sha keccak
  have frame : Crypto.Keccak256.ARM64.frameBase (digestChild s copied sha keccak) =
      s.sp - BitVec.ofNat 64 832 := by
    unfold Crypto.Keccak256.ARM64.frameBase
    rw [sp]
    change (s.sp - 432#64) - 400#64 = _
    rw [BitVec.sub_sub]
    rfl
  obtain ⟨_, span, _⟩ := codeLoaded_iff.mp entry.wrapperLoaded
  have valid : (⟨base, 132⟩ : Region).Valid := by
    simpa only [wrapper_bytes, show (program base calls).base = base from rfl] using span
  have localSite : (⟨base, 132⟩ : Region).Contains (base + 100#64) :=
    caller_region_contains_offset _ valid 100 (by change 100 < 132; decide)
  change ¬(Crypto.Keccak256.ARM64.callMemory keccak (digestChild s copied sha keccak) 328).scope.protected
    ((digestChild s copied sha keccak).readReg64 .lr)
  simp only [BorrowScope.protected, Crypto.Keccak256.CallMemory.scope,
    Crypto.Keccak256.ARM64.callMemory, x0, x1, frame, linked]
  rintro ((input | image) | (digest | frameIn))
  · exact stackSeparate _ ⟨localSite, (stack_spot entry.stack 432 328 (by decide) (by decide)).2 _ input⟩
  · exact imageSeparate _ ⟨image, localSite⟩
  · exact digestSeparate _ ⟨digest, localSite⟩
  · exact stackSeparate _ ⟨localSite, (stack_spot entry.stack 832 400 (by decide) (by decide)).2 _ frameIn⟩

theorem keccak_branch_run {base target sha keccak : Address} {calls : CallWords} {s : State}
    (entry : RawCopyEntry base target calls s)
    (resources : KeccakResources keccak s)
    (relocations : DigestRelocations base sha keccak calls)
    (wrapperSeparate : (⟨base, 132⟩ : Region).Disjoint (stackOwned s))
    (wrapperDigest : (digestRegion s).Disjoint ⟨base, 132⟩)
    (wrapperImage : (keccakImage keccak).Disjoint ⟨base, 132⟩)
    (selected : selector s ≠ 0#64) (fpcr : BitVec 32) :
    ∃ copied copyEvents out events,
      ∃ done : Discv5.Copy.ARM64.Completed (copyState s target) copied copyEvents,
      Steps (program base calls) s out ∧
      LinkedKeccak keccak (digestChild s copied sha keccak) (message s) out events ∧
      out.pc = base + 100#64 ∧
      let child := digestChild s copied sha keccak
      let memoryEntry := (keccak_entry entry resources done selected).1
      let call : Crypto.Keccak256.ARM64.Invocation keccak :=
        ⟨child, fpcr, message s, 328, memoryEntry, (keccak_entry entry resources done selected).2⟩
      ∃ scheduled, call.Execution (stationary call.memory.scope) events scheduled ∧
        events.length ≤ call.bound ∧ (Crypto.Keccak256.ARM64.Result call scheduled.cpu ∧ scheduled.fpcr = fpcr) ∧
        ∀ event ∈ events, CallAccess call.memory.scope (observedAccessEvent event) := by
  obtain ⟨copied, copyEvents, before, done, resume, _, _, _, _, _⟩ := copy_stage entry
  have args := copy_return_registers entry done
  have dispatched := digest_call_step args resume (wrapper_after_copy entry done wrapperSeparate) done.2.2 relocations
  obtain ⟨caller, load⟩ := keccak_entry (sha := sha) entry resources done selected
  let child := digestChild s copied sha keccak
  let call : Crypto.Keccak256.ARM64.Invocation keccak :=
    ⟨child, fpcr, message s, 328, caller, load⟩
  obtain ⟨out, events, imported, scheduled, run, bound, result, access⟩ :=
    keccak_linked_call caller load fpcr (stationary call.memory.scope)
      (keccak_return_unborrowed entry done resume wrapperSeparate wrapperDigest wrapperImage selected)
  obtain ⟨code, _, native, _⟩ := imported.native
  have returned := imported.returns.trans (digest_child_link (sha := sha) (keccak := keccak) args resume)
  rw [if_neg selected] at returned
  exact ⟨copied, copyEvents, out, events, done, steps_join (steps_join before dispatched) (keccak_steps native),
    imported, returned, scheduled, run, bound, result, access⟩

end Discv5.Hash.ARM64
