import ImportedProofs.Discv5RandomARM64.CopyChild

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Discv5.Reseed.ARM64 (Word linkState codeLoaded_through_cells)
open Discv5.ARM64.SHA256 (LinkedCall)
open Discv5.Copy.ARM64 (Within)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

structure BodyAuthority (base sha copy : Word) (calls : BranchWords) (s : State) : Prop where
  child : ChildAuthority s sha
  live : s.status = .Running
  rootValid : (⟨s.readReg64 .x19, 152⟩ : Region).Valid
  keyReadable : ∀ p, (⟨keyAddress s, 32⟩ : Region).Contains p → s.mem.canRead p 1 = true
  counterReadable : ∀ p, (counterRegion s).Contains p → s.mem.canRead p 1 = true
  counterWritable : ∀ p, (counterRegion s).Contains p → s.mem.canWrite p 1 = true
  scratchKey : (scratch s).Disjoint ⟨keyAddress s, 32⟩
  ownValid : (wrapperImage base).Valid
  ownLoaded : (program base calls).CodeLoaded s.mem
  ownScratch : (wrapperImage base).Disjoint (scratch s)
  ownCounter : (wrapperImage base).Disjoint (counterRegion s)
  shaLoaded : (Crypto.ARM64.Imported.program sha).CodeLoaded s.mem
  shaCounter : (callerImage sha).Disjoint (counterRegion s)
  copyLoaded : Discv5.Copy.ARM64.ImageLoaded copy s.mem
  copyValid : (copyImage copy).Valid
  copyScratch : (copyImage copy).Disjoint (scratch s)
  copyCounter : (copyImage copy).Disjoint (counterRegion s)
  outputValid : (output s).Valid
  outputWrite : ∀ p, (output s).Contains p → s.mem.canWrite p 1 = true
  outputScratch : (output s).Disjoint (scratch s)
  outputKey : (output s).Disjoint ⟨keyAddress s,32⟩
  outputCounter : (output s).Disjoint (counterRegion s)
  outputCode : (output s).Disjoint (copyImage copy)
  outputWrapper : (output s).Disjoint (wrapperImage base)
  outputSHA : (output s).Disjoint (callerImage sha)
  copyReturnAligned : (base + 144#64).toNat % 4 = 0
  copyReturnSeparate : ¬ Within copy 48 (base + 144#64)

theorem key_region_valid {base sha copy : Word} {calls : BranchWords} {s : State}
    (body : BodyAuthority base sha copy calls s) : (⟨keyAddress s,32⟩ : Region).Valid := by
  have root := body.rootValid
  change (s.readReg64 .x19).toNat + 152 ≤ 2^64 at root
  change (s.readReg64 .x19 + 112#64).toNat + 32 ≤ 2^64
  rw [BitVec.toNat_add, show (112#64 : Word).toNat = 112 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

theorem body_key_access {base sha copy : Word} {calls : BranchWords} {s : State}
    (body : BodyAuthority base sha copy calls s) : KeyAccess s := by
  have a := body.child
  have fit := stash_valid s sha a
  have read (slot : Nat) (lo : 3 ≤ slot) (hi : slot < 7) :
      8 * (slot - 3) + 8 ≤ 32 := by omega
  have source (slot : Nat) :
      sourceWordAddress s slot = keyAddress s + BitVec.ofNat 64 (8 * (slot - 3)) := by
    unfold sourceWordAddress keyAddress
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply beq_iff_eq.mpr
    apply BitVec.eq_of_toNat_eq
    change (s.sp &&& 15#64).toNat = 0
    rw [BitVec.toNat_and, show (15#64 : Word).toNat = 2^4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact a.aligned
  · intro slot
    exact caller_region_write s.mem (stashed s) fit
      (fun p hp => a.writable p (stash_in_scratch s sha a hp)) (8 * slot.val) 8
      (by change 8 * slot.val + 8 ≤ 64; have := slot.isLt; omega)
  · intro slot lo hi
    rw [source]
    exact caller_region_read s.mem ⟨keyAddress s,32⟩ (key_region_valid body)
      body.keyReadable _ _ (read slot lo hi)
  · intro slot lo hi k
    rw [source,BitVec.add_assoc, ← BitVec.ofNat_add]
    apply Nat.le_trans (by decide : 56 ≤ 64)
    apply caller_outside_delta (stashed s) fit
    intro inside
    have key := caller_region_contains_offset (⟨keyAddress s,32⟩ : Region) (key_region_valid body)
      (8 * (slot - 3) + k.val) (by
        change 8 * (slot - 3) + k.val < 32
        have := read slot lo hi
        have := k.isLt
        omega)
    exact body.scratchKey _ ⟨stash_in_scratch s sha a inside,key⟩

theorem body_counter_access {base sha copy : Word} {calls : BranchWords} {s : State}
    (body : BodyAuthority base sha copy calls s) : CounterAccess s := by
  have a := body.child
  have fit := stash_valid s sha a
  have zero : BitVec.ofNat 64 0 = 0#64 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [counterRegion, zero, BitVec.add_zero] using
      caller_region_read s.mem (counterRegion s) a.validCounter body.counterReadable 0 8 (by change 8 ≤ 8; decide)
  · exact caller_region_write s.mem (stashed s) fit
      (fun p hp => a.writable p (stash_in_scratch s sha a hp)) 56 8 (by change 64 ≤ 64; decide)
  · simpa only [counterRegion, zero, BitVec.add_zero] using
      caller_region_write s.mem (counterRegion s) a.validCounter body.counterWritable 0 8 (by change 8 ≤ 8; decide)
  · intro k
    apply Nat.le_trans (by decide : 56 ≤ 64)
    apply caller_outside_delta (stashed s) fit
    intro inside
    have reached := caller_region_contains_offset (counterRegion s) a.validCounter k.val k.isLt
    exact a.separateCounter _ ⟨stash_in_scratch s sha a inside,reached⟩

theorem body_preparation_images {base sha copy : Word} {calls : BranchWords} {s : State}
    (body : BodyAuthority base sha copy calls s) (key : KeyAccess s) (counter : CounterAccess s) :
    ((program base calls).CodeLoaded (withHeader s).mem ∧ (program base calls).CodeLoaded (withKey s).mem ∧
      (program base calls).CodeLoaded (counterUpdate (withKey s)).mem) ∧
    (Crypto.ARM64.Imported.program sha).CodeLoaded (linkState (prepared s) sha).mem := by
  have a := body.child
  have stashFit := stash_valid s sha a
  refine ⟨?_, ?_⟩
  · obtain ⟨h,k,c,_⟩ := prepared_code key counter body.ownLoaded (fun i hi => by
      change i < 184 at hi
      have hit := caller_region_contains_offset (wrapperImage base) body.ownValid i hi
      exact ⟨caller_outside_delta (stashed s) stashFit _ (fun h =>
          body.ownScratch _ ⟨hit,stash_in_scratch s sha a h⟩),
        caller_outside_delta (counterRegion s) a.validCounter _ (fun h => body.ownCounter _ ⟨hit,h⟩)⟩)
    exact ⟨h,k,c⟩
  · apply codeLoaded_through_cells body.shaLoaded
    intro i hi
    change i < 896 at hi
    have hit := caller_region_contains_offset (callerImage sha) a.validSHA i hi
    apply prepared_outside s key counter
    · apply caller_outside_delta (stashed s) stashFit
      exact fun h => a.separateSHA _ ⟨stash_in_scratch s sha a h,hit⟩
    · exact caller_outside_delta (counterRegion s) a.validCounter _ (fun h => body.shaCounter _ ⟨hit,h⟩)

theorem own_after_sha {base sha copy : Word} {calls : BranchWords} {s after : State} {fpcr : BitVec 32}
    {events : List InstructionObservation} (body : BodyAuthority base sha copy calls s)
    (key : KeyAccess s) (counter : CounterAccess s)
    (called : LinkedCall sha (linkState (prepared s) sha) (message s) 64 fpcr after events) :
    (program base calls).CodeLoaded after.mem := by
  apply codeLoaded_through_cells body.ownLoaded
  intro i hi
  change i < 184 at hi
  have inside := caller_region_contains_offset (wrapperImage base) body.ownValid i hi
  exact sha_preserves_cell key counter body.child called _
    (fun h => body.ownScratch _ ⟨inside,h⟩) (fun h => body.ownCounter _ ⟨inside,h⟩)

theorem copy_image_preserved {target : Word} {m n : Memory}
    (loaded : Discv5.Copy.ARM64.ImageLoaded target m) (valid : (copyImage target).Valid)
    (unchanged : ∀ p, (copyImage target).Contains p → n.cells p = m.cells p) :
    Discv5.Copy.ARM64.ImageLoaded target n := by
  intro i
  obtain ⟨alignment, executable, original⟩ := loaded i
  let p := target + BitVec.ofNat 64 (4 * i.val)
  have cells : CellsOnRange n m p 4 := by
    intro j fit
    apply unchanged
    have near := caller_region_contains_offset (copyImage target) valid (4 * i.val + j)
      (by change 4*i.val + j < 48; have := i.isLt; omega)
    simpa only [p, copyImage, BitVec.ofNat_add, BitVec.add_assoc] using near
  refine ⟨alignment, (canExec_cells_eq _ _ _ _ cells).trans executable, ?_⟩
  have word := congrArg (fun data : BitVec 64 => data.setWidth 32)
    (readSized_cells_eq _ _ p .W32 false cells)
  have same : n.read32 p = m.read32 p := by
    simpa [Memory.readSized, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)] using word
  exact same.trans original

theorem copy_after_sha {base sha copy : Word} {calls : BranchWords} {s after : State} {fpcr : BitVec 32}
    {events : List InstructionObservation} (body : BodyAuthority base sha copy calls s)
    (key : KeyAccess s) (counter : CounterAccess s)
    (loaded : (Crypto.ARM64.Imported.program sha).CodeLoaded (linkState (prepared s) sha).mem)
    (called : LinkedCall sha (linkState (prepared s) sha) (message s) 64 fpcr after events) :
    CopyAuthority base copy after := by
  have regs := sha_registers key called
  have a := body.child
  have sameOut : output after = output s := by simp only [output,remaining,regs.destination,regs.remaining]
  have sameDigest : digest after = digest s := by simp only [digest,regs.stack]
  have geo := local_geometry s sha a
  have observed := child_trace (base := base) (calls := calls) key counter a body.live loaded called
  refine
    { aligned := by rw [regs.stack]; exact a.aligned
      returnAligned := body.copyReturnAligned
      returnSeparate := body.copyReturnSeparate
      sourceValid := ?_
      sourceRead := ?_
      outputValid := sameOut.symm ▸ body.outputValid
      outputWrite := ?_
      outputSource := ?_
      outputCode := sameOut.symm ▸ body.outputCode
      copyValid := body.copyValid
      copyLoaded := copy_image_preserved body.copyLoaded body.copyValid
        (fun p hp => sha_preserves_cell key counter a called p
          (fun h => body.copyScratch _ ⟨hp,h⟩) (fun h => body.copyCounter _ ⟨hp,h⟩)) }
  · rw [sameDigest]
    change (s.sp + 64#64).toNat + 32 ≤ 2^64
    rw [geo.2.1]
    exact a.room
  · intro p hp
    rw [sameDigest] at hp
    exact fetched_preserves_reads observed p
      (prepared_read s key counter p (a.readable p (digest_in_scratch s sha a hp)))
  · intro p hp
    rw [sameOut] at hp
    have unchanged := sha_preserves_cell key counter a called p
      (fun h => body.outputScratch _ ⟨hp,h⟩) (fun h => body.outputCounter _ ⟨hp,h⟩)
    unfold Memory.canWrite Memory.allPerm Memory.perm
    rw [unchanged]
    exact body.outputWrite _ hp
  · rw [sameOut,sameDigest]
    exact fun p h => body.outputScratch p ⟨h.1,digest_in_scratch s sha a h.2⟩

end Discv5.Random.ARM64
