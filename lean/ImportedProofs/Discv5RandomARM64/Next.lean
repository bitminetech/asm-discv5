import ImportedProofs.Discv5RandomARM64.BlockEffect

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Discv5.Reseed.ARM64 (Word codeLoaded_through_cells)

set_option maxRecDepth 16384
set_option maxHeartbeats 1700000

theorem output_tail {base : Word} {s after : State}
    (fit : (output s).Valid) (result : BlockEffect base s after) :
    (output after).Valid ∧ ∀ p, (output after).Contains p → (output s).Contains p := by
  let consumed := min (remaining s) 32
  have size : consumed ≤ remaining s := Nat.min_le_left ..
  have diff : remaining after = remaining s - consumed := result.remaining
  have start : (output after).base = (output s).base + BitVec.ofNat 64 consumed := result.destination
  have cap : (output s).base.toNat + remaining s ≤ 2 ^ 64 := fit
  by_cases zero : remaining after = 0
  · constructor
    · change (output after).base.toNat + remaining after ≤ 2^64
      rw [zero,Nat.add_zero]
      exact Nat.le_of_lt (output after).base.isLt
    · intro p h
      change (output after).base.toNat ≤ p.toNat ∧ p.toNat < (output after).base.toNat + remaining after at h
      omega
  · have startNat : (output after).base.toNat = (output s).base.toNat + consumed := by
      have small : consumed < 2^64 := by dsimp [consumed]; omega
      rw [start,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
        Nat.mod_eq_of_lt (by omega : (output s).base.toNat + consumed < 2^64)]
    constructor
    · change (output after).base.toNat + remaining after ≤ 2^64
      rw [startNat]
      omega
    · intro p h
      change (output after).base.toNat ≤ p.toNat ∧ p.toNat < (output after).base.toNat + remaining after at h
      change (output s).base.toNat ≤ p.toNat ∧ p.toNat < (output s).base.toNat + remaining s
      rw [startNat] at h
      omega

theorem next_body {base sha copy : Word} {calls : BranchWords} {s after : State}
    (body : BodyAuthority base sha copy calls s) (result : BlockEffect base s after) :
    BodyAuthority base sha copy calls after := by
  have sameScratch : scratch after = scratch s := by simp only [scratch,result.stack]
  have sameKey : keyAddress after = keyAddress s := by simp only [keyAddress,result.root]
  have sameCounter : counterRegion after = counterRegion s := by
    simp only [counterRegion,counterAddress,result.root]
  obtain ⟨outFit,subset⟩ := output_tail body.outputValid result
  have write (p : Word) (h : s.mem.canWrite p 1 = true) : after.mem.canWrite p 1 = true := by
    unfold Memory.canWrite Memory.allPerm at h ⊢
    rwa [result.permissions p]
  have noChunk (p : Word) (outside : ¬ (output s).Contains p) : ¬ (chunkOutput s).Contains p :=
    fun h => outside (chunk_output_sub h)
  have child : ChildAuthority after sha := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, body.child.validSHA⟩
    · rw [result.stack]
      exact body.child.aligned
    · rw [result.stack]
      exact body.child.reserve
    · rw [result.stack]
      exact body.child.room
    · intro p h
      rw [sameScratch] at h
      exact result.readable p (noChunk p (fun hit => body.outputScratch p ⟨hit,h⟩)) (body.child.readable p h)
    · intro p h
      rw [sameScratch] at h
      exact write p (body.child.writable p h)
    · rw [sameScratch,sameCounter]
      exact body.child.separateCounter
    · rw [sameCounter]
      exact body.child.validCounter
    · rw [sameScratch]
      exact body.child.separateSHA
  refine
    { child := child
      live := result.live
      rootValid := ?_
      keyReadable := ?_
      counterReadable := ?_
      counterWritable := ?_
      scratchKey := ?_
      ownValid := body.ownValid
      ownLoaded := ?_
      ownScratch := ?_
      ownCounter := ?_
      shaLoaded := ?_
      shaCounter := ?_
      copyLoaded := ?_
      copyValid := body.copyValid
      copyScratch := ?_
      copyCounter := ?_
      outputValid := outFit
      outputWrite := fun p h => write p (body.outputWrite p (subset p h))
      outputScratch := ?_
      outputKey := ?_
      outputCounter := ?_
      outputCode := fun p h => body.outputCode p ⟨subset p h.1,h.2⟩
      outputWrapper := fun p h => body.outputWrapper p ⟨subset p h.1,h.2⟩
      outputSHA := fun p h => body.outputSHA p ⟨subset p h.1,h.2⟩
      copyReturnAligned := body.copyReturnAligned
      copyReturnSeparate := body.copyReturnSeparate }
  · rw [result.root]
    exact body.rootValid
  · intro p hp
    rw [sameKey] at hp
    exact result.readable p (noChunk p (fun h => body.outputKey p ⟨h,hp⟩)) (body.keyReadable p hp)
  · intro p hp
    rw [sameCounter] at hp
    exact result.readable p (noChunk p (fun h => body.outputCounter p ⟨h,hp⟩)) (body.counterReadable p hp)
  · intro p hp
    rw [sameCounter] at hp
    exact write p (body.counterWritable p hp)
  · rw [sameScratch,sameKey]
    exact body.scratchKey
  · apply codeLoaded_through_cells body.ownLoaded
    intro i hi
    change i < 184 at hi
    have hit := caller_region_contains_offset (wrapperImage base) body.ownValid i hi
    exact result.untouched _ (fun h => body.ownScratch _ ⟨hit,h⟩) (fun h => body.ownCounter _ ⟨hit,h⟩)
      (noChunk _ (fun h => body.outputWrapper _ ⟨h,hit⟩))
  · rw [sameScratch]
    exact body.ownScratch
  · rw [sameCounter]
    exact body.ownCounter
  · apply codeLoaded_through_cells body.shaLoaded
    intro i hi
    change i < 896 at hi
    have hit := caller_region_contains_offset (callerImage sha) body.child.validSHA i hi
    exact result.untouched _ (fun h => body.child.separateSHA _ ⟨h,hit⟩) (fun h => body.shaCounter _ ⟨hit,h⟩)
      (noChunk _ (fun h => body.outputSHA _ ⟨h,hit⟩))
  · rw [sameCounter]
    exact body.shaCounter
  · apply copy_image_preserved body.copyLoaded body.copyValid
    intro p hp
    exact result.untouched p (fun h => body.copyScratch _ ⟨hp,h⟩) (fun h => body.copyCounter _ ⟨hp,h⟩)
      (noChunk p (fun h => body.outputCode _ ⟨h,hp⟩))
  · rw [sameScratch]
    exact body.copyScratch
  · rw [sameCounter]
    exact body.copyCounter
  · rw [sameScratch]
    exact fun p h => body.outputScratch p ⟨subset p h.1,h.2⟩
  · rw [sameKey]
    exact fun p h => body.outputKey p ⟨subset p h.1,h.2⟩
  · rw [sameCounter]
    exact fun p h => body.outputCounter p ⟨subset p h.1,h.2⟩

end Discv5.Random.ARM64
