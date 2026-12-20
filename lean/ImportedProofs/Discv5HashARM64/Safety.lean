import ImportedProofs.Discv5HashARM64.Footprint

namespace Discv5.Hash.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Discv5.ARM64.SHA256 (modelAuthority)

def copyAccessEvent (event : Discv5.Copy.ARM64.Observation) : AccessEvent where
  reads p := (∃ i, i < 4 ∧ p = event.pc + BitVec.ofNat 64 i) ∨
    ∃ a width, event.read = some (a, width) ∧ ∃ i < width, p = a + BitVec.ofNat 64 i
  writes p := ∃ a width, event.write = some (a, width) ∧ ∃ i < width, p = a + BitVec.ofNat 64 i
  releases _ := False
  changesProtection _ := False

theorem copy_call_access {base copy sha keccak : Address} {calls : CallWords} {s copied : State}
    {seen : List Discv5.Copy.ARM64.Observation}
    (entry : Entry base copy sha keccak calls s)
    (done : Discv5.Copy.ARM64.Completed (copyState s copy) copied seen)
    {event : Discv5.Copy.ARM64.Observation} (present : event ∈ seen) :
    CallAccess (wrapperScope base copy sha keccak s) (copyAccessEvent event) := by
  have ⟨_, fetch, read, write⟩ :=
    (_root_.ARM64.discv5_copy.equal.memorySafety _ _ _ (copy_entry entry.raw) done).1 event present
  have ⟨valid, owned⟩ := payload_valid entry.raw.stack entry.raw.limit
  refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
  · intro p h
    rcases h with ⟨i, fit, rfl⟩ | ⟨_, _, access, i, fit, rfl⟩
    · exact .inl (.inr (.inl (region_of_within (copyCode copy) entry.raw.copyValid (fetch i fit).1)))
    · exact .inl (.inr (.inr (.inr (.inr
        (region_of_within (sourceRegion s) entry.raw.sourceValid (read _ _ access i fit).1)))))
  · intro p h
    obtain ⟨_, _, access, i, fit, rfl⟩ := h
    exact .inl (owned _ (region_of_within (payloadRegion s) valid (write _ _ access i fit).1))

private theorem enlarge_access {inner outer : BorrowScope} {access : AccessEvent}
    (held : ∀ p, inner.protected p → outer.protected p)
    (writes : ∀ p, inner.exclusive p → outer.exclusive p)
    (granted : CallAccess inner access) : CallAccess outer access :=
  ⟨fun p h => held p (granted.1 p h), fun p h => writes p (granted.2.1 p h),
    granted.2.2.1, granted.2.2.2⟩

theorem digest_call_access {base copy sha keccak : Address} {calls : CallWords}
    {s copied after : State} {copyEvents : List Discv5.Copy.ARM64.Observation}
    {events : List InstructionObservation} {fpcr : BitVec 32}
    (entry : Entry base copy sha keccak calls s)
    (done : Discv5.Copy.ARM64.Completed (copyState s copy) copied copyEvents)
    (ran : DigestExecution sha keccak s copied fpcr after events)
    {event : InstructionObservation} (present : event ∈ events) :
    CallAccess (wrapperScope base copy sha keccak s) (observedAccessEvent event) := by
  let child := digestChild s copied sha keccak
  have args := copy_return_registers entry.raw done
  have ⟨_, sp, input, digest, _, _⟩ := digest_child_registers args sha keccak
  have extent : callerInput child 328 = localRegion s := by
    unfold callerInput localRegion
    rw [show child.readReg64 .x0 = _ from input]
  have output : callerOutput child = digestRegion s := by
    unfold callerOutput digestRegion
    rw [show child.readReg64 .x1 = _ from digest]
  have inOwned := (stack_spot entry.raw.stack 432 328 (by decide) (by decide)).2
  cases ran with
  | sha256 choose called =>
    obtain ⟨audit, checked⟩ := called.auditedTrace
    have grant := observed_call_access sha child (message s) 328 (modelAuthority child.mem)
      (sha_entry (keccak := keccak) entry.raw (entry.shaResources choose) done choose).1 audit events checked.safe event present
    have frame : callerStack child = ⟨s.sp - BitVec.ofNat 64 848, 416⟩ := by
      unfold callerStack
      rw [show entryStack child = _ from sha_call_frame args]
    have frameOwned := (stack_spot entry.raw.stack 848 416 (by decide) (by decide)).2
    have read (p : Address) (h : (shaBorrowScope sha child 328).protected p) :
        (wrapperScope base copy sha keccak s).protected p := by
      change ((callerInput child 328).Contains p ∨ (callerImage sha).Contains p) ∨
        ((callerOutput child).Contains p ∨ (callerStack child).Contains p) at h
      rw [extent, output, frame] at h
      rcases h with (input | image) | (output | stack)
      · exact .inr (.inl (inOwned p input))
      · exact .inl (.inr (.inr (.inl image)))
      · exact .inr (.inr output)
      · exact .inr (.inl (frameOwned p stack))
    have write (p : Address) (h : (shaBorrowScope sha child 328).exclusive p) :
        (wrapperScope base copy sha keccak s).exclusive p := by
      change (callerOutput child).Contains p ∨ (callerStack child).Contains p at h
      rw [output, frame] at h
      exact h.elim Or.inr (fun found => .inl (frameOwned p found))
    exact enlarge_access read write grant
  | keccak256 choose called =>
    have ⟨permit, loaded⟩ := keccak_entry (sha := sha) entry.raw entry.keccakResources done choose
    have outside := keccak_return_unborrowed (sha := sha) entry.raw done (copy_resume_at entry.raw done)
      entry.wrapperSeparate entry.wrapperDigest entry.wrapperKeccak choose
    let context := Crypto.Keccak256.ARM64.callMemory keccak child 328
    obtain ⟨_, _, _, _, access⟩ :=
      linked_keccak_scheduled permit loaded outside called (stationary context.scope) 0 fpcr
    have frame : Crypto.Keccak256.ARM64.frameBase child = s.sp - BitVec.ofNat 64 832 := by
      unfold Crypto.Keccak256.ARM64.frameBase
      rw [show child.sp = _ from sp]
      change (s.sp - 432#64) - 400#64 = _
      rw [BitVec.sub_sub]
      rfl
    have frameOwned := (stack_spot entry.raw.stack 832 400 (by decide) (by decide)).2
    have bodyIn : context.input = localRegion s := extent
    have outIn : context.digest = digestRegion s := output
    have frameIn : context.frame = ⟨s.sp - BitVec.ofNat 64 832, 400⟩ := by
      change (⟨Crypto.Keccak256.ARM64.frameBase child, 400⟩ : Region) = _
      rw [frame]
    have read (p : Address) (h : context.scope.protected p) :
        (wrapperScope base copy sha keccak s).protected p := by
      change (context.input.Contains p ∨ (keccakImage keccak).Contains p) ∨
        (context.digest.Contains p ∨ context.frame.Contains p) at h
      rw [bodyIn, outIn, frameIn] at h
      rcases h with (input | image) | (output | stack)
      · exact .inr (.inl (inOwned p input))
      · exact .inl (.inr (.inr (.inr (.inl image))))
      · exact .inr (.inr output)
      · exact .inr (.inl (frameOwned p stack))
    have write (p : Address) (h : context.scope.exclusive p) :
        (wrapperScope base copy sha keccak s).exclusive p := by
      change context.digest.Contains p ∨ context.frame.Contains p at h
      rw [outIn, frameIn] at h
      exact h.elim Or.inr (fun found => .inl (frameOwned p found))
    exact enlarge_access read write (access event present)

def CallTrace.accesses (seen : CallTrace) : List AccessEvent :=
  seen.entered.map observedAccessEvent ++ seen.copied.map copyAccessEvent ++ seen.dispatched.map observedAccessEvent ++
    seen.digest.map observedAccessEvent ++ seen.returned.map observedAccessEvent

theorem memory_accesses {base copy sha keccak : Address} {calls : CallWords} {s out : State}
    {seen : CallTrace} (entry : Entry base copy sha keccak calls s)
    (done : Completed base copy sha keccak calls s out seen) :
    ∀ event ∈ seen.accesses, CallAccess (wrapperScope base copy sha keccak s) event := by
  have ran := done.result entry
  obtain ⟨copied, after, _, copiedOk, _, imported, _⟩ := ran.phases
  intro event h
  simp only [CallTrace.accesses, List.mem_append] at h
  rcases h with (((head | copyStep) | dispatchStep) | digestStep) | tail
  · obtain ⟨actual, found, rfl⟩ := List.mem_map.mp head
    rw [ran.enteredSpec] at found
    exact local_call_access entry actual (.inl found)
  · obtain ⟨actual, found, rfl⟩ := List.mem_map.mp copyStep
    exact copy_call_access entry copiedOk found
  · obtain ⟨actual, found, rfl⟩ := List.mem_map.mp dispatchStep
    rw [ran.dispatchSpec] at found
    exact local_call_access entry actual (.inr (.inl found))
  · obtain ⟨actual, found, rfl⟩ := List.mem_map.mp digestStep
    exact digest_call_access entry copiedOk imported found
  · obtain ⟨actual, found, rfl⟩ := List.mem_map.mp tail
    rw [ran.returnSpec] at found
    exact local_call_access entry actual (.inr (.inr found))

theorem trace_race_free {base copy sha keccak : Address} {calls : CallWords} {s out : State}
    {seen : CallTrace} (entry : Entry base copy sha keccak calls s)
    (done : Completed base copy sha keccak calls s out seen) :
    ∀ ownEvent ∈ seen.accesses, ∀ external,
      EnvironmentAccess (wrapperScope base copy sha keccak s) external → ¬DataRace ownEvent external := by
  intro event present external peer
  exact borrow_accesses_race_free _ _ _ (memory_accesses entry done event present) peer

end Discv5.Hash.ARM64
