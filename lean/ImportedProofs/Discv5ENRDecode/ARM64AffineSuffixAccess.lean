import ImportedProofs.Discv5ENRDecode.ARM64AffinePrefixAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents frameReturnEvents
  restoreCode restore_code_events)
open Crypto.P256.ModPow.ARM64 (address popLocal popLocal_effect)
open Discv5.Imported.Secp256k1PointAffine.ARM64

private theorem affineProductKeeps {initial s : State} (site : ProductSite) (regs : AfterPowerRegisters initial s) :
    AfterPowerRegisters initial (site.result s) :=
  ⟨(site.stack s).trans regs.stack, (site.saved s 19#5 (by decide) (by decide)).trans regs.xy,
    (site.saved s 20#5 (by decide) (by decide)).trans regs.point,
    (site.saved s 28#5 (by decide) (by decide)).trans regs.table⟩

private theorem affineExitReady {initial s : State} (grants : ExitGrants s)
    (stack : s.sp = localStack initial) (older : List InstructionObservation)
    (prior : ∀ e ∈ frameEnterEvents initial.pc initial.sp 96#64, e ∈ older)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop) :
    ReplayReady paint (replayWritten known (older.map observationAccesses))
      ((decodedEvents exit s).map observationAccesses) := by
  let popped := runDecoded popLocal s
  have poppedSP : popped.sp = s.sp + 64#64 := by unfold popped; rw [popLocal_effect]; rfl
  have savedSP : popped.sp = initial.sp - 96#64 := by rw [poppedSP, stack, localStack]; bv_omega
  have align : popped.spAligned = true := by
    change (popped.sp &&& 15#64 == 0#64) = true
    rw [poppedSP, grants.aligned]
    rfl
  have readable (i : Fin 12) : popped.mem.canRead (popped.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    have same : popped.mem = s.mem := by unfold popped; rw [popLocal_effect]; rfl
    rw [same, poppedSP]
    exact grants.readable i
  have trace : decodedEvents exit s = [instructionObservation (address .sp .sp 64) s] ++
      frameReturnEvents popped.pc (initial.sp - 96#64) 96#64 (popped.mem.read64 (popped.sp + 8#64)) := by
    rw [show exit = popLocal ++ restoreCode 96#64 from rfl, decodedEvents_append]
    change [instructionObservation (address .sp .sp 64) s] ++ decodedEvents (restoreCode 96#64) popped = _
    rw [restore_code_events _ _ align readable]
    exact congrArg (fun sp => [instructionObservation (address .sp .sp 64) s] ++
      frameReturnEvents popped.pc sp 96#64 (popped.mem.read64 (popped.sp + 8#64))) savedSP
  apply keccakReadyWithReads
  intro e member a read _
  rw [trace, List.mem_append, List.mem_singleton] at member
  rcases member with rfl | later
  · exact nomatch read
  · obtain ⟨e, saved, writes⟩ := armFrameReturnReads _ _ _ _ _ e later a read
    exact replayWritten_iff.mpr (.inr ⟨_, List.mem_map_of_mem (prior e saved), writes⟩)

attribute [local irreducible] ProductSite.result productEvents

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem affineSuffixReady {initial s : State} (regs : AfterPowerRegisters initial s)
    (grants : ExitGrants (exitEntry s)) (earlier : List InstructionObservation)
    (saved : ∀ e ∈ frameEnterEvents initial.pc initial.sp 96#64, e ∈ earlier)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (x : availableSpan paint (replayWritten known (earlier.map observationAccesses)) (initial.readReg64 .x1) 32)
    (y : availableSpan paint (replayWritten known (earlier.map observationAccesses)) (initial.readReg64 .x1 + 32#64) 32)
    (inverse : availableSpan paint (replayWritten known (earlier.map observationAccesses)) (localStack initial) 32)
    (one : availableSpan paint (replayWritten known (earlier.map observationAccesses)) (oneAddress initial) 32)
    (table : availableSpan paint (replayWritten known (earlier.map observationAccesses))
      (initial.pc + BitVec.ofNat 64 modulusOffset) 40) :
    let tail := productEvents .xProduct s ++ productEvents .xDecode (xDecodeEntry s) ++
      productEvents .yProduct (yProductEntry s) ++ productEvents .yDecode (yDecodeEntry s) ++ decodedEvents exit (exitEntry s)
    ReplayReady paint (replayWritten known (earlier.map observationAccesses)) (tail.map observationAccesses) ∧
    ∀ i < 64, replayWritten known ((earlier ++ tail).map observationAccesses) (initial.readReg64 .x0 + BitVec.ofNat 64 i) := by
  let a := productEvents .xProduct s
  let b := productEvents .xDecode (xDecodeEntry s)
  let c := productEvents .yProduct (yProductEntry s)
  let d := productEvents .yDecode (yDecodeEntry s)
  let leave := decodedEvents exit (exitEntry s)
  let before := replayWritten known (earlier.map observationAccesses)
  let afterA := replayWritten before (a.map observationAccesses)
  let afterB := replayWritten before ((a ++ b).map observationAccesses)
  let afterC := replayWritten before ((a ++ b ++ c).map observationAccesses)
  have rA : AfterPowerRegisters initial (xDecodeEntry s) := affineProductKeeps .xProduct regs
  have rB : AfterPowerRegisters initial (yProductEntry s) := affineProductKeeps .xDecode rA
  have rC : AfterPowerRegisters initial (yDecodeEntry s) := affineProductKeeps .yProduct rB
  have rD : AfterPowerRegisters initial (exitEntry s) := affineProductKeeps .yDecode rC
  have aProof := affineProductReady .xProduct s paint before (show availableSpan paint before (s.readReg64 .x20) 32 from regs.point.symm ▸ x)
    (show availableSpan paint before s.sp 32 from regs.stack.symm ▸ inverse) (regs.table.symm ▸ table)
  have xOut : availableSpan paint afterA (initial.readReg64 .x0) 32 := by
    intro i small _
    have wrote := aProof.2 i small
    change replayWritten before (a.map observationAccesses) (s.readReg64 .x19 + BitVec.ofNat 64 i) at wrote
    rw [regs.xy] at wrote
    exact wrote
  have bOne : availableSpan paint afterA ((xDecodeEntry s).sp + 32#64) 32 := by
    rw [rA.stack]
    exact availableSpan_after one _
  have bProof := affineProductReady .xDecode (xDecodeEntry s) paint afterA (show availableSpan paint afterA ((xDecodeEntry s).readReg64 .x19) 32 from rA.xy.symm ▸ xOut)
    bOne (rA.table.symm ▸ availableSpan_after table _)
  have cLeft : availableSpan paint afterB ((yProductEntry s).readReg64 .x20 + 32#64) 32 := by
    rw [rB.point]
    exact availableSpan_after y _
  have cProof := affineProductReady .yProduct (yProductEntry s) paint afterB cLeft
    (show availableSpan paint afterB (yProductEntry s).sp 32 from rB.stack.symm ▸ availableSpan_after inverse _) (rB.table.symm ▸ availableSpan_after table _)
  have dLeft : availableSpan paint afterC ((yDecodeEntry s).readReg64 .x19 + 32#64) 32 := by
    intro i small _
    change replayWritten before ((a ++ b ++ c).map observationAccesses) _
    rw [List.map_append, replayWritten_append, rC.xy]
    have wrote := cProof.2 i small
    change replayWritten afterB (c.map observationAccesses)
      ((yProductEntry s).readReg64 .x19 + 32#64 + BitVec.ofNat 64 i) at wrote
    rw [rB.xy] at wrote
    exact wrote
  have dOne : availableSpan paint afterC ((yDecodeEntry s).sp + 32#64) 32 := by
    rw [rC.stack]
    exact availableSpan_after one _
  have dProof := affineProductReady .yDecode (yDecodeEntry s) paint afterC dLeft
    dOne (rC.table.symm ▸ availableSpan_after table _)
  have ready : ReplayReady paint before ((a ++ b ++ c ++ d).map observationAccesses) := by
    rw [List.map_append, replayReady_append]
    refine ⟨?_, dProof.1⟩
    rw [List.map_append, replayReady_append]
    refine ⟨?_, cProof.1⟩
    rw [List.map_append, replayReady_append]
    exact ⟨aProof.1, bProof.1⟩
  have exitReady := affineExitReady grants rD.stack (earlier ++ (a ++ b ++ c ++ d))
    (fun e member => List.mem_append_left _ (saved e member)) paint known
  change ReplayReady paint before ((a ++ b ++ c ++ d ++ leave).map observationAccesses) ∧
    ∀ i < 64, replayWritten known ((earlier ++ (a ++ b ++ c ++ d ++ leave)).map observationAccesses) _
  constructor
  · rw [List.map_append, replayReady_append]
    refine ⟨ready, ?_⟩
    rw [List.map_append, replayWritten_append] at exitReady
    exact exitReady
  · intro i small
    by_cases first : i < 32
    · apply knownFromEarlier (first := earlier ++ (a ++ b))
      · intro e member
        rcases List.mem_append.mp member with initial | output
        · exact List.mem_append_left _ initial
        · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ output)))
      · rw [List.map_append, replayWritten_append, List.map_append, replayWritten_append]
        have wrote := bProof.2 i first
        change replayWritten afterA (b.map observationAccesses) ((xDecodeEntry s).readReg64 .x19 + BitVec.ofNat 64 i) at wrote
        rw [rA.xy] at wrote
        exact wrote
    · apply knownFromEarlier (first := earlier ++ (a ++ b ++ c ++ d))
      · intro e member
        rcases List.mem_append.mp member with initial | output
        · exact List.mem_append_left _ initial
        · exact List.mem_append_right _ (List.mem_append_left _ output)
      · rw [List.map_append, replayWritten_append, List.map_append, replayWritten_append]
        have wrote := dProof.2 (i - 32) (by omega)
        change replayWritten afterC (d.map observationAccesses)
          ((yDecodeEntry s).readReg64 .x19 + 32#64 + BitVec.ofNat 64 (i - 32)) at wrote
        rw [rC.xy, BitVec.add_assoc, ← show BitVec.ofNat 64 32 = 32#64 from rfl, ← BitVec.ofNat_add,
          show 32 + (i - 32) = i by omega] at wrote
        exact wrote

end Discv5.ENRDecode.ARM64
