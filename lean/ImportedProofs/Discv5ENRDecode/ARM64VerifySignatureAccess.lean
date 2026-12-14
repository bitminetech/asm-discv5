import ImportedProofs.Discv5ENRDecode.ARM64VerifySignatureLoads

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.Imported.Secp256k1Verify.ARM64

set_option maxRecDepth 14000

structure VerifySignatureOperands (s : State) (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop) : Prop where
  key : availableSpan paint known (s.readReg64 .x0) 33
  image : availableSpan paint known s.pc 0x1418
  signature : availableSpan paint known (s.readReg64 .x2) 64

structure VerifySignatureAccess (s : State) (events : List InstructionObservation)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop) : Prop where
  ready : ReplayReady paint known (events.map observationAccesses)
  saved : ∀ e ∈ decodedEvents entryCode s, e ∈ events

theorem VerifySignatureAccess.append {s : State} {events tail : List InstructionObservation}
    {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (front : VerifySignatureAccess s events paint known)
    (remainder : ReplayReady paint (replayWritten known (events.map observationAccesses))
      (tail.map observationAccesses)) : VerifySignatureAccess s (events ++ tail) paint known :=
  ⟨by rw [List.map_append, replayReady_append]; exact ⟨front.ready, remainder⟩,
    fun e m => List.mem_append_left _ (front.saved e m)⟩

private theorem VerifySignatureAccess.gate {s t : State} {events : List InstructionObservation}
    {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop} {op : Instr}
    (front : VerifySignatureAccess s events paint known) (pure : wrapperNoRead op = true) :
    VerifySignatureAccess s (events ++ [instructionObservation op t]) paint known :=
  front.append (keccakReadyNoReads (by
    intro e m
    obtain rfl := List.mem_singleton.mp m
    exact wrapperNoRead_instruction pure _))

theorem verifyReadRAccess {s t : State} {events : List InstructionObservation}
    {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (entry : Entry s) (ops : VerifySignatureOperands s paint known)
    (shape : hasReadRTrace s t events) : VerifySignatureAccess s events paint known := by
  obtain ⟨atRead, front, dispatch, _, _, _, _, pointers, rfl, _⟩ := shape
  have before : VerifySignatureAccess s front paint known :=
    ⟨(verifyDispatchEvidence entry dispatch paint known ops.key ops.image).1, verifyDispatchContainsEntry dispatch⟩
  apply before.append
  apply verifyReadRReady
  rw [pointers.signature]
  exact availableSpan_after (fun i hi => ops.signature i (by omega)) _

theorem verifyZeroRAccess {s t : State} {events : List InstructionObservation}
    {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (entry : Entry s) (ops : VerifySignatureOperands s paint known)
    (shape : hasZeroRTrace s t events) : VerifySignatureAccess s events paint known := by
  obtain ⟨_, _, prior, _, _, _, rfl, _⟩ := shape
  exact (verifyReadRAccess entry ops prior).gate (by decide : wrapperNoRead zeroR = true)

theorem verifyCompareRAccess {s t : State} {events : List InstructionObservation}
    {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (entry : Entry s) (ops : VerifySignatureOperands s paint known)
    (shape : hasCompareRTrace s t events) : VerifySignatureAccess s events paint known := by
  obtain ⟨_, _, prior, _, _, _, ptr, rfl, _⟩ := shape
  apply (verifyZeroRAccess entry ops prior).append
  apply verifyCompareRReady
  rw [ptr]
  exact availableSpan_after (availableSpan_slice ops.image orderRecordOffset 32 (by decide +kernel)) _

theorem verifyRangeRAccess {s t : State} {events : List InstructionObservation}
    {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (entry : Entry s) (ops : VerifySignatureOperands s paint known)
    (shape : hasRangeRTrace s t events) : VerifySignatureAccess s events paint known := by
  obtain ⟨_, _, prior, _, _, _, rfl, _⟩ := shape
  exact (verifyCompareRAccess entry ops prior).gate (by decide : wrapperNoRead rangeR = true)

theorem verifyReadSAccess {s t : State} {events : List InstructionObservation}
    {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (entry : Entry s) (ops : VerifySignatureOperands s paint known)
    (shape : hasReadSTrace s t events) : VerifySignatureAccess s events paint known := by
  obtain ⟨_, _, prior, _, _, _, ptr, rfl, _⟩ := shape
  apply (verifyRangeRAccess entry ops prior).append
  apply verifyReadSReady
  rw [ptr]
  exact availableSpan_after (availableSpan_slice ops.signature 32 32 (by decide)) _

theorem verifyZeroSAccess {s t : State} {events : List InstructionObservation}
    {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (entry : Entry s) (ops : VerifySignatureOperands s paint known)
    (shape : hasZeroSTrace s t events) : VerifySignatureAccess s events paint known := by
  obtain ⟨_, _, prior, _, _, _, rfl, _⟩ := shape
  exact (verifyReadSAccess entry ops prior).gate (by decide : wrapperNoRead zeroS = true)

theorem verifyCompareSAccess {s t : State} {events : List InstructionObservation}
    {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (entry : Entry s) (ops : VerifySignatureOperands s paint known)
    (shape : hasCompareSTrace s t events) : VerifySignatureAccess s events paint known := by
  obtain ⟨_, _, prior, pc, _, _, rfl, _⟩ := shape
  apply (verifyZeroSAccess entry ops prior).append
  apply verifyCompareSReady
  rw [pc, BitVec.add_assoc]
  exact availableSpan_after (availableSpan_slice ops.image 0x13f8 32 (by decide +kernel)) _

theorem verifyRangeSAccess {s t : State} {events : List InstructionObservation}
    {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (entry : Entry s) (ops : VerifySignatureOperands s paint known)
    (shape : hasRangeSTrace s t events) : VerifySignatureAccess s events paint known := by
  obtain ⟨_, _, prior, _, _, _, rfl, _⟩ := shape
  exact (verifyCompareSAccess entry ops prior).gate (by decide : wrapperNoRead rangeS = true)

theorem verifyAcceptedSignatureAccess {s t : State} {events : List InstructionObservation}
    {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (entry : Entry s) (ops : VerifySignatureOperands s paint known)
    (shape : hasAcceptedSignatureTrace s t events) : VerifySignatureAccess s events paint known := by
  obtain ⟨_, _, prior, _, _, _, rfl, _⟩ := shape
  exact (verifyRangeSAccess entry ops prior).append
    (keccakReadyNoReads (wrapperNoRead_events (by decide) _))

theorem verifyPublishAccess {s t out : State} {front tail : List InstructionObservation}
    {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (entry : Entry s) (access : VerifySignatureAccess s front paint known)
    (sp : t.sp = s.sp - 928#64) (publication : PublishedTrace t out tail) :
    ReplayReady paint known ((front ++ tail).map observationAccesses) := by
  obtain ⟨write, exit, _, rfl⟩ := publication
  rw [← List.append_assoc, List.map_append, replayReady_append]
  refine ⟨(access.append (keccakReadyNoReads (wrapperNoRead_events (by decide) _))).ready,
    verifyRestoreReady entry ((publish_effect t write).stack.trans sp) exit ?_ paint known⟩
  exact fun e m => List.mem_append_left _ (access.saved e m)

end Discv5.ENRDecode.ARM64
