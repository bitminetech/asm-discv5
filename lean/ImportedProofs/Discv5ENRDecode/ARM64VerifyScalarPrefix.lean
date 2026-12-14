import ImportedProofs.Discv5ENRDecode.ARM64VerifyScalarAccess
import ImportedProofs.Secp256k1Verify.ARM64.Setup

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.Imported.Secp256k1Verify
open Discv5.Imported.Secp256k1Verify.ARM64
open Discv5.Imported.Secp256k1LiftX (ProjectivePoint liftX)

set_option maxRecDepth 20000
set_option maxHeartbeats 7500000

structure VerifyScalarPrefix (s staged out : State) (point : ProjectivePoint)
    (events : List InstructionObservation) (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop) : Prop where
  run : LinkedExecution (images s.pc) s events out
  prepared : Prepared s staged point
  computed : ComputedScalars s staged out (inputR s) (inputS s) (inputHash s)
  ready : VerifySignatureAccess s events paint known
  key : availableSpan paint (replayWritten known (events.map observationAccesses)) (s.sp - 928#64) 96
  signatureR : availableSpan paint (replayWritten known (events.map observationAccesses))
    (s.sp - 928#64 + 544#64) 32
  generator : ∀ off ∈ [96, 128, 160], availableSpan paint
    (replayWritten known (events.map observationAccesses)) (s.sp - 928#64 + BitVec.ofNat 64 off) 32
  scalars : ∀ off ∈ [672, 704], availableSpan paint
    (replayWritten known (events.map observationAccesses)) (s.sp - 928#64 + BitVec.ofNat 64 off) 32

theorem verifyScalarPrefix {s : State} {point : ProjectivePoint}
    {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (entry : Entry s) (ops : VerifySignatureOperands s paint known)
    (digest : availableSpan paint known (s.readReg64 .x1) 32)
    (key : liftX (inputTag s) (inputX s) = some point)
    (signature : signatureAllowed (inputR s) (inputS s) = true) :
    ∃ events prepared out, VerifyScalarPrefix s prepared out point events paint known ∧ events.length ≤ 237426 := by
  obtain ⟨rPos, rBound, sPos, sBound, _⟩ := (signatureAllowed_iff _ _).mp signature
  obtain ⟨sigEvents, a, sigRun, sigCost, admitted, sigShape⟩ := entry.accept_signature key signature
  obtain ⟨hashEvents, b, hashRun, hashCost, saved, hashShape⟩ := entry.prepare_hash admitted sigRun
  obtain ⟨constantEvents, c, constantRun, constantCost, prepared, constantShape, _⟩ := entry.setup hashRun saved
  obtain ⟨scalarEvents, d, scalarRun, scalarCost, computed, scalarShape⟩ :=
    entry.computeScalars constantRun prepared.state prepared.pc prepared.inputs rBound sPos sBound
  let throughHash := sigEvents ++ hashEvents
  let setup := throughHash ++ constantEvents
  have hashReady := verifyPrepareHashAccess ops digest admitted
    (verifyAcceptedSignatureAccess entry ops sigShape) hashShape
  have constantsReady := verifyConstantSetupReady entry hashRun saved paint
    (replayWritten known (throughHash.map observationAccesses)) (availableSpan_after ops.image _)
  have setupReady : VerifySignatureAccess s setup paint known := hashReady.append (constantShape ▸ constantsReady.1)
  have constantsWritten : ∀ off ∈ [768#64, 800#64, 96#64, 128#64, 160#64], ∀ i < 32,
      replayWritten known (setup.map observationAccesses) (s.sp - 928#64 + off + BitVec.ofNat 64 i) := by
    intro off mem i small
    rw [← saved.stack]
    change replayWritten known ((throughHash ++ constantEvents).map observationAccesses) _
    rw [List.map_append, replayWritten_append, constantShape]
    exact constantsReady.2 off mem i small
  have signatureSlots := verifyAcceptedSignatureWritten sigShape known
  have hashSlot := verifyPrepareHashWritten hashShape known
  have fourSlots : ∀ off ∈ [544, 576, 608, 768, 800],
      availableSpan paint (replayWritten known (setup.map observationAccesses)) (s.sp - 928#64 + BitVec.ofNat 64 off) 32 := by
    intro off mem i small _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact knownFromEarlier (fun event hm => List.mem_append_left _ (List.mem_append_left _ hm)) (signatureSlots.1 i small)
    · exact knownFromEarlier (fun event hm => List.mem_append_left _ (List.mem_append_left _ hm)) (signatureSlots.2 i small)
    · exact knownFromEarlier (fun event hm => List.mem_append_left _ (List.mem_append_right _ hm))
        (by simpa only [admitted.stack] using hashSlot i small)
    · exact constantsWritten 768 (by decide) i small
    · exact constantsWritten 800 (by decide) i small
  obtain ⟨scalarReady, scalarWritten⟩ := verifyScalarReady scalarShape paint
    (replayWritten known (setup.map observationAccesses)) fourSlots (availableSpan_after ops.image _)
  refine ⟨setup ++ scalarEvents, c, d, ⟨scalarRun, prepared, computed, setupReady.append scalarReady, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i small _
    exact knownFromEarlier (fun event hm => List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hm))) (verifyAcceptedSignaturePointWritten entry ops sigShape i small)
  · intro i small _
    exact knownFromEarlier (fun event hm => List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hm))) (signatureSlots.1 i small)
  · intro off mem i small _
    apply knownFromEarlier (first := setup) (fun event hm => List.mem_append_left _ hm)
    have fixed : BitVec.ofNat 64 off ∈ [768#64, 800#64, 96#64, 128#64, 160#64] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> decide
    exact constantsWritten _ fixed i small
  · rw [List.map_append, replayWritten_append]
    exact scalarWritten
  · change (((sigEvents ++ hashEvents) ++ constantEvents) ++ scalarEvents).length ≤ _
    simp only [List.length_append, hashCost, constantCost]
    omega

end Discv5.ENRDecode.ARM64
