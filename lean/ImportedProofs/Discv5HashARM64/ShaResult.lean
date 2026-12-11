import ImportedProofs.Discv5HashARM64.ShaEntry
import ImportedProofs.Discv5HashARM64.ABI

namespace Discv5.Hash.ARM64

open Arm64 Crypto.ARM64.Imported Discv5.ARM64.SHA256
open Crypto.Baseline (Region)

theorem sha_steps {base sha : Address} {calls : CallWords} {s out : State}
    (run : Steps (Crypto.ARM64.Imported.program sha) s out) :
    Steps (program base calls) s out := by
  induction run with
  | refl s => exact .refl s
  | step head _ tail =>
    apply Steps.step _ tail
    have upstream (p : Address) : (Crypto.ARM64.Imported.program sha).externAt? p = none := by
      simp [Crypto.ARM64.Imported.program, Program.ofWords, Program.externAt?, Program.hookAtOff?]
    have wrapper (p : Address) : (program base calls).externAt? p = none := wrapper_no_hooks base p calls
    cases head with
    | exec running fetched =>
      apply Step.exec running
      simpa only [Program.fetchMem, wrapper, upstream] using fetched
    | halt_unmapped running missing _ =>
      refine Step.halt_unmapped running ?_ (wrapper _)
      simpa only [Program.fetchMem, wrapper, upstream] using missing
    | extern _ hooked => simp only [upstream] at hooked; contradiction
    | extern_fault _ hooked => simp only [upstream] at hooked; contradiction

theorem sha_resume_step {base : Address} {calls : CallWords} {s : State}
    (loaded : (program base calls).CodeLoaded s.mem) (address : s.pc = base + 92#64)
    (running : s.status = .Running) :
    ObservedSteps (program base calls) s [observation (base + 92#64) (base + 100#64) s.sp s.sp]
      (s.setPC (base + 100#64)) := by
  have static : (program base calls).fetch (base + 92#64) = some (.b 8#64) :=
    (wrapper_fetch base calls ⟨23, by decide⟩).trans
      (show decode 0x14000002#32 = _ from by decide +kernel)
  rw [← address] at static
  have fetched := loaded_fetch_of_fetch loaded static
  have next : (program base calls).evalInst (.b 8#64) s = s.setPC (base + 100#64) := by
    change s.setPC (s.pc + 8#64) = _
    rw [address, BitVec.add_assoc]
    rfl
  have path : ObservedSteps (program base calls) s [instructionObservation (.b 8#64) s]
      (s.setPC (base + 100#64)) := .step (.permitted rfl) running fetched (next.symm ▸ ObservedSteps.nil _)
  have observes : instructionObservation (.b 8#64) s = observation (base + 92#64) (base + 100#64) s.sp s.sp := by
    simp (config := {decide := true}) [instructionObservation, observation, dataAccesses, execInstWithSvc,
      State.setPC, address, BitVec.add_assoc]
  rwa [observes] at path

set_option maxHeartbeats 3000000 in
theorem sha_branch_result {base target sha keccak : Address} {calls : CallWords} {s : State}
    (entry : RawCopyEntry base target calls s)
    (resources : ShaResources sha s)
    (relocations : DigestRelocations base sha keccak calls)
    (wrapperSeparate : (⟨base, 132⟩ : Region).Disjoint (stackOwned s))
    (wrapperDigest : (digestRegion s).Disjoint ⟨base, 132⟩)
    (selected : selector s = 0#64) (fpcr : BitVec 32) :
    ∃ copied copyEvents after events out,
      Discv5.Copy.ARM64.Completed (copyState s target) copied copyEvents ∧
      LinkedCall sha (digestChild s copied sha keccak) (message s) 328 fpcr after events ∧
      ObservedSteps (program base calls) after
        (observation (base + 92#64) (base + 100#64) (stackInputAddress s) (stackInputAddress s) ::
          returnTrace (base + 100#64) (stackInputAddress s) (s.readReg64 .lr)) out ∧
      Steps (program base calls) s out ∧ out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧
      out.status = .Running ∧ ModeledCPUABI s out ∧ out.readReg64 .x0 = 0#64 ∧
      memoryBytes32 out.mem (digestAddress s) = (reference (selector s) (input s)).2.map UInt8.toBitVec ∧
      (∀ p, ¬(stackOwned s).Contains p → ¬(digestRegion s).Contains p → out.mem.cells p = s.mem.cells p) := by
  obtain ⟨copied, copyEvents, before, done, resume, _, _, _, _, _⟩ := copy_stage entry
  have args := copy_return_registers entry done
  have dispatch := digest_call_step args resume (wrapper_after_copy entry done wrapperSeparate) done.2.2 relocations
  let child := digestChild s copied sha keccak
  obtain ⟨caller, load⟩ := sha_entry (keccak := keccak) entry resources done selected
  obtain ⟨after, events, called⟩ := sha_linked_call sha child (message s) 328 fpcr caller load
  have returned := called.returnAddress.trans (digest_child_link (sha := sha) (keccak := keccak) args resume)
  rw [if_pos selected] at returned
  have ⟨_, childSP, _, digest, mem, _⟩ := digest_child_registers args sha keccak
  have ⟨frameValid, frameOwned⟩ := stack_spot entry.stack 848 416 (by decide) (by decide)
  have keep (p : Address)
      (outside : ¬(⟨s.sp - BitVec.ofNat 64 848, 416⟩ : Region).Contains p)
      (outDigest : ¬(digestRegion s).Contains p) : after.mem.cells p = copied.mem.cells p := by
    have far := caller_outside_delta (digestRegion s) resources.digestValid p outDigest
    have frameFar := caller_outside_delta _ frameValid p outside
    have cell := called.frame p (by rw [sha_call_frame args]; exact frameFar) (by rw [digest]; exact far)
    rw [mem] at cell
    exact cell
  have frameSave (p : Address) (inSave : (savedRegion s).Contains p) :
      ¬(⟨s.sp - BitVec.ofNat 64 848, 416⟩ : Region).Contains p := by
    intro overlap
    have low := inSave.1
    have high := overlap.2
    change (s.sp - BitVec.ofNat 64 96).toNat ≤ p.toNat at low
    change p.toNat < (s.sp - BitVec.ofNat 64 848).toNat + 416 at high
    rw [stack_address entry.stack 96 (by decide)] at low
    rw [stack_address entry.stack 848 (by decide)] at high
    have := entry.stack.reserve
    omega
  have loading : (program base calls).CodeLoaded after.mem := by
    apply native_image_preserved entry.wrapperLoaded
    intro i fit
    rw [wrapper_bytes] at fit
    obtain ⟨_, bound, _⟩ := codeLoaded_iff.mp entry.wrapperLoaded
    have valid : (⟨base, 132⟩ : Region).Valid := by
      simpa only [wrapper_bytes, show (program base calls).base = base from rfl] using bound
    let p := base + BitVec.ofNat 64 i
    have inside := caller_region_contains_offset _ valid i fit
    have noStack : ¬(stackOwned s).Contains p := fun h => wrapperSeparate p ⟨inside, h⟩
    exact (keep p (fun h => noStack (frameOwned p h)) (fun h => wrapperDigest p ⟨h, inside⟩)).trans
      (copy_exterior entry done p noStack)
  let resumeState := after.setPC (base + 100#64)
  have resumeStep := sha_resume_step loading returned called.running
  have afterSP := called.abi.stack.trans childSP
  rw [afterSP] at resumeStep
  have frame : ∀ p, ¬(⟨s.sp - BitVec.ofNat 64 848, 416⟩ : Region).Contains p →
      ¬(digestRegion s).Contains p → resumeState.mem.cells p = copied.mem.cells p := keep
  have ⟨finish, link, restoredSP, saved⟩ := return_after_call entry done resources.stackRead
    resources.digestSeparate wrapperSeparate wrapperDigest frameOwned frameSave frame
    (called.abi.stack.trans childSP) (show resumeState.pc = _ from rfl) called.running
  have abi := reload_abi entry done called.abi (restored := resumeState) rfl rfl rfl rfl rfl rfl restoredSP saved
  have appendix := observed_append resumeStep finish
  refine ⟨copied, copyEvents, after, events, reload resumeState, done, called, appendix,
    steps_join (steps_join (steps_join before dispatch) (sha_steps called.actualSteps)) appendix.erase,
    link, restoredSP, called.running, abi, called.status, ?_, ?_⟩
  · have output := called.digest
    rw [digest] at output
    change memoryBytes32 after.mem (digestAddress s) = _
    rw [output]
    simp [reference, selected, message]
  · intro p outside digestApart
    exact (keep p (fun h => outside (frameOwned p h)) digestApart).trans (copy_exterior entry done p outside)

end Discv5.Hash.ARM64
