import ImportedProofs.Discv5HashARM64.ABI

namespace Discv5.Hash.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.Keccak256 (wordAddress)
open Crypto.Keccak256.ARM64 (OutsideFrameWords frameBase)

theorem keccak_frame_address {s copied : State} {sha keccak : Address} (args : CopyReturn s copied) :
    frameBase (digestChild s copied sha keccak) = s.sp - BitVec.ofNat 64 832 := by
  have sp := (digest_child_registers args sha keccak).2.1
  unfold frameBase
  rw [sp]
  change (s.sp - 432#64) - 400#64 = _
  rw [BitVec.sub_sub]
  rfl

theorem keccak_outside_frame {s copied : State} {sha keccak : Address}
    (args : CopyReturn s copied) (stack : StackEntry s) {p : Address}
    (outside : ¬(⟨s.sp - BitVec.ofNat 64 832, 400⟩ : Region).Contains p) :
    OutsideFrameWords (frameBase (digestChild s copied sha keccak)) p := by
  rw [keccak_frame_address args]
  intro i hi j atByte
  apply outside
  rw [atByte]
  simp only [wordAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ (stack_spot stack 832 400 (by decide) (by decide)).1 _
    (by change 8*i+j.val < 400; have := j.isLt; omega)

set_option maxHeartbeats 3000000 in
theorem keccak_branch_result {base target sha keccak : Address} {calls : CallWords} {s : State}
    (entry : RawCopyEntry base target calls s)
    (resources : KeccakResources keccak s)
    (relocations : DigestRelocations base sha keccak calls)
    (wrapperSeparate : (⟨base, 132⟩ : Region).Disjoint (stackOwned s))
    (wrapperDigest : (digestRegion s).Disjoint ⟨base, 132⟩)
    (wrapperImage : (keccakImage keccak).Disjoint ⟨base, 132⟩)
    (selected : selector s ≠ 0#64) (fpcr : BitVec 32) :
    ∃ copied copyEvents after events out,
      Discv5.Copy.ARM64.Completed (copyState s target) copied copyEvents ∧
      LinkedKeccak keccak (digestChild s copied sha keccak) (message s) after events ∧
      ObservedSteps (program base calls) after (returnTrace (base + 100#64)
        (stackInputAddress s) (s.readReg64 .lr)) out ∧
      Steps (program base calls) s out ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = .Running ∧ ModeledCPUABI s out ∧
      out.readReg64 .x0 = 0#64 ∧
      memoryBytes32 out.mem (digestAddress s) = (reference (selector s) (input s)).2.map UInt8.toBitVec ∧
      (∀ p, ¬(stackOwned s).Contains p → ¬(digestRegion s).Contains p → out.mem.cells p = s.mem.cells p) := by
  obtain ⟨copied, copyEvents, after, events, done, run, called, resumed, _⟩ :=
    keccak_branch_run entry resources relocations wrapperSeparate wrapperDigest wrapperImage selected fpcr
  have args := copy_return_registers entry done
  have ⟨_, childSP, _, digest, mem, _⟩ := digest_child_registers args sha keccak
  have sp := called.abi.stack.trans childSP
  have frameOwned := (stack_spot entry.stack 832 400 (by decide) (by decide)).2
  have keep (p : Address)
      (outside : ¬(⟨s.sp - BitVec.ofNat 64 832, 400⟩ : Region).Contains p)
      (outDigest : ¬(digestRegion s).Contains p) : after.mem.cells p = copied.mem.cells p := by
    have far := caller_outside_delta (digestRegion s) resources.digestValid p outDigest
    have cell := called.frame p (keccak_outside_frame args entry.stack outside) (by
      rw [digest]
      exact far)
    rw [mem] at cell
    exact cell
  have frameSave (p : Address) (inSave : (savedRegion s).Contains p) :
      ¬(⟨s.sp - BitVec.ofNat 64 832, 400⟩ : Region).Contains p := by
    intro overlap
    have low := inSave.1
    have high := overlap.2
    change (s.sp - BitVec.ofNat 64 96).toNat ≤ p.toNat at low
    change p.toNat < (s.sp - BitVec.ofNat 64 832).toNat + 400 at high
    rw [stack_address entry.stack 96 (by decide)] at low
    rw [stack_address entry.stack 832 (by decide)] at high
    have := entry.stack.reserve
    omega
  obtain ⟨finished, link, restoredSP, saved⟩ := return_after_call entry done resources.stackRead
    resources.digestSeparate wrapperSeparate wrapperDigest frameOwned frameSave keep sp resumed called.running
  have abi := reload_abi entry done called.abi rfl rfl rfl rfl rfl rfl restoredSP saved
  refine ⟨copied, copyEvents, after, events, reload after, done, called, finished, steps_join run finished.erase, link, restoredSP, called.running, abi, called.status, ?_, ?_⟩
  · have output := called.digest
    rw [digest] at output
    change memoryBytes32 after.mem (digestAddress s) = _
    rw [output]
    simp [reference, selected, message]
  · intro p outside digestApart
    exact (keep p (fun h => outside (frameOwned p h)) digestApart).trans (copy_exterior entry done p outside)

end Discv5.Hash.ARM64
