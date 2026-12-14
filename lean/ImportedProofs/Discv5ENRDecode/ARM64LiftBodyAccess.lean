import ImportedProofs.Discv5ENRDecode.ARM64LiftPrefixAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice stackRegion)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.Imported.Secp256k1LiftX.ARM64

theorem availableSpan_slice {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    {base : BitVec 64} {length : Nat} (whole : availableSpan paint known base length)
    (offset width : Nat) (fits : offset + width ≤ length) :
    availableSpan paint known (base + BitVec.ofNat 64 offset) width := by
  intro i valid
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact whole (offset + i) (by omega)

private theorem liftedRawBase (s : State) : (LimbSlot.rawX.region s).base = s.sp - 288#64 := by
  change (s.sp - 448#64) + 160#64 = _
  bv_omega

attribute [local irreducible] afterTag afterCoordinate readyToEncode Call.fieldEvents
attribute [local irreducible] Crypto.P256.ModPow.ARM64.Invocation.trace

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem liftCheckedBodyReady {s : State} (entry : LiftEntry s) (trace : CheckedTrace s)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (input : availableSpan paint known (s.readReg64 .x1) 33)
    (image : availableSpan paint known s.pc (exponentOffset + 32)) :
    ReplayReady paint known (trace.events.map observationAccesses) ∧
    (∀ i < 32, replayWritten known (trace.events.map observationAccesses)
      ((LimbSlot.pointX.region s).base + BitVec.ofNat 64 i)) ∧
    (∀ i < 32, replayWritten known (trace.events.map observationAccesses)
      ((LimbSlot.radicand.region s).base + BitVec.ofNat 64 i)) ∧
    (∀ i < 32, replayWritten known (trace.events.map observationAccesses)
      ((LimbSlot.candidate.region s).base + BitVec.ofNat 64 i)) ∧
    (∀ i < 32, replayWritten known (trace.events.map observationAccesses)
      ((LimbSlot.scratch.region s).base + BitVec.ofNat 64 i)) := by
  let tag := decodedEvents Block.tag.ops s
  let coord := decodedEvents Block.coordinate.ops (afterTag s)
  let localWrite := decodedEvents LocalStore.coordinate.setup (afterCoordinate s)
  let rad := radicandEvents (readyToEncode s)
  let power := Call.squareRoot.headEvents trace.rhsState ++ trace.power.trace
  let square := Call.squareY.fieldEvents .mul trace.powerState
  let headTrace := tag ++ coord ++ localWrite
  let afterPrefix := replayWritten known (headTrace.map observationAccesses)
  let afterRad := replayWritten known ((headTrace ++ rad).map observationAccesses)
  let afterPower := replayWritten known ((headTrace ++ rad ++ power).map observationAccesses)
  have tagReady := liftTagAccess entry.entryGeometry.prefix paint known (by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using input 0 (by decide))
  have coordinate : availableSpan paint known (s.readReg64 .x1 + 1#64) 32 :=
    availableSpan_slice input 1 32 (by decide)
  have constants : availableSpan paint known (LimbSlot.prime.region s).base 72 :=
    availableSpan_slice image modulusOffset 72 (by decide +kernel)
  have modulus : availableSpan paint known (s.pc + BitVec.ofNat 64 modulusOffset) 32 :=
    fun i small => constants i (by omega)
  have coordinateReady := liftCoordinateAccess entry.entryGeometry.prefix entry.entryGeometry.coordinateGrant
    paint (replayWritten known (tag.map observationAccesses)) (availableSpan_after coordinate _)
    (availableSpan_after modulus _)
  have stores := liftLocalStoreAccess .coordinate (afterCoordinate s) paint
    (replayWritten known ((tag ++ coord).map observationAccesses))
  obtain ⟨pool, _⟩ := entry.modulusResources.rangeResources entry.entryGeometry
  have coordinateSP : (afterCoordinate s).sp = s.sp - 288#64 := by
    unfold afterCoordinate
    exact (coordinate_decision (afterTag s) entry.entryGeometry.coordinateGrant pool).stack.trans
      (tag_outcome s entry.entryGeometry.prefix).stack
  have raw : availableSpan paint afterPrefix (LimbSlot.rawX.region s).base 32 := by
    intro i small _
    change replayWritten known ((tag ++ coord ++ localWrite).map observationAccesses) _
    rw [List.map_append, replayWritten_append, liftedRawBase, ← coordinateSP]
    have done := stores.2 i small
    rw [LocalStore.slot, BitVec.add_zero] at done
    change replayWritten (replayWritten known ((tag ++ coord).map observationAccesses))
      (localWrite.map observationAccesses) ((afterCoordinate s).sp + BitVec.ofNat 64 i) at done
    exact done
  have r2 : availableSpan paint known (LimbSlot.montgomeryR2.region s).base 32 :=
    availableSpan_slice image (modulusOffset + 72) 32 (by decide +kernel)
  have seven : availableSpan paint known (LimbSlot.montgomerySeven.region s).base 32 :=
    availableSpan_slice image sevenOffset 32 (by decide +kernel)
  have exponent : availableSpan paint known (LimbSlot.exponent.region s).base 32 :=
    availableSpan_slice image exponentOffset 32 (Nat.le_refl _)
  have table40 : availableSpan paint known (LimbSlot.prime.region s).base 40 :=
    fun i small => constants i (by omega)
  obtain ⟨radReady, xWrite, radWrite⟩ := liftRadicandReady trace.radicandStages trace.opened.pc
    (entry.started trace.opened).registers paint afterPrefix raw
    (availableSpan_after r2 _) (availableSpan_after seven _) (availableSpan_after table40 _)
  have radKnown : availableSpan paint afterRad (LimbSlot.radicand.region s).base 32 := by
    intro i small _
    change replayWritten known ((headTrace ++ rad).map observationAccesses) _
    rw [List.map_append, replayWritten_append]
    exact radWrite i small
  obtain ⟨powerReady, powerWrite⟩ := liftPowerReady trace.radicand.pc trace.radicand.resources.registers
    trace.power trace.powerCPU paint afterRad radKnown (availableSpan_after exponent _)
    (availableSpan_after constants _)
  have candidate : availableSpan paint afterPower (LimbSlot.candidate.region s).base 32 := by
    intro i small _
    change replayWritten known ((headTrace ++ rad ++ power).map observationAccesses) _
    rw [List.map_append, replayWritten_append]
    exact powerWrite i small
  obtain ⟨squareReady, squareWrite⟩ := liftFieldReady .squareY .mul trace.powered.pc trace.powered.fields.registers
    paint afterPower candidate candidate (availableSpan_after table40 _)
  have firstReady : ReplayReady paint known (headTrace.map observationAccesses) := by
    change ReplayReady paint known ((tag ++ coord ++ localWrite).map observationAccesses)
    rw [List.map_append, replayReady_append]
    refine ⟨?_, stores.1⟩
    rw [List.map_append, replayReady_append]
    exact ⟨tagReady, coordinateReady⟩
  change ReplayReady paint known ((headTrace ++ rad ++ power ++ square).map observationAccesses) ∧ _
  constructor
  · rw [List.map_append, replayReady_append]
    refine ⟨?_, squareReady⟩
    rw [List.map_append, replayReady_append]
    refine ⟨?_, powerReady⟩
    rw [List.map_append, replayReady_append]
    exact ⟨firstReady, radReady⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i small
    apply knownFromEarlier (first := headTrace ++ rad)
      (all := headTrace ++ rad ++ power ++ square)
      (fun e included => List.mem_append_left square (List.mem_append_left power included))
    rw [List.map_append, replayWritten_append]
    exact xWrite i small
  · intro i small
    apply knownFromEarlier (first := headTrace ++ rad)
      (all := headTrace ++ rad ++ power ++ square)
      (fun e included => List.mem_append_left square (List.mem_append_left power included))
    rw [List.map_append, replayWritten_append]
    exact radWrite i small
  · intro i small
    apply knownFromEarlier (first := headTrace ++ rad ++ power)
      (all := headTrace ++ rad ++ power ++ square) (fun e included => List.mem_append_left square included)
    rw [List.map_append, replayWritten_append]
    exact powerWrite i small
  · intro i small
    change replayWritten known ((headTrace ++ rad ++ power ++ square).map observationAccesses) _
    rw [List.map_append, replayWritten_append]
    exact squareWrite i small

end Discv5.ENRDecode.ARM64
