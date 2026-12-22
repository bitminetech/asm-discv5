import ImportedProofs.Discv5ENRDecode.ARM64CurveRange

namespace Discv5.ENRDecode.ARM64.Curve

open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Secp256k1.LiftX Crypto.Secp256k1.LiftX.ARM64

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

variable {b : BitVec 64} {s u v : State} {paint : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation} {i : CallIndex}

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents_append saveCode save_code_events frameEnterEvents)
open Crypto.Poly1305.ARM64 (run_append callerEnter)
open Crypto.Secp256k1.ModPow.ARM64 (mask_aligned)
open Crypto.HMACSHA256 (stackRegion_aligned)

theorem save_trace (c : Invocation b s) :
    decodedEvents (saveCode 96#64) s = frameEnterEvents s.pc s.sp 96#64 := by
  apply save_code_events
  · exact beq_iff_eq.mpr (mask_aligned s.sp c.stackAlignment)
  · exact mask_aligned _ (stackRegion_aligned s.sp 96 c.stackAlignment (by decide)
      (by have := c.stackAvailable; omega))
  · intro i
    rw [← saved_base]
    exact caller_region_write _ _ c.saved_valid
      (fun p h => c.stackWrite.write p (c.storage_valid.saved p h))
      _ _ (by change _ ≤ 96; have := i.isLt; omega)

theorem frame_in (c : Invocation b s) (e : InstructionObservation)
    (he : e ∈ frameEnterEvents s.pc s.sp 96#64) : e ∈ startTrace s := by
  rw [startTrace,prologue,decodedEvents_append,decodedEvents_append,enter,callerEnter,
    decodedEvents_append,save_trace c]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he))

theorem start_access (c : Invocation b s)
    (key : availableSpan paint known (inputBuffer s).base 33) :
    ReplayReady paint known ((startTrace s).map observationAccesses) := by
  have noReads : ReplayReady paint known ((decodedEvents (enter ++ setup) s).map observationAccesses) := by
    apply keccakReadyNoReads
    intro e member
    rw [decodedEvents_append,enter,callerEnter,decodedEvents_append,save_trace c,
      List.mem_append,List.mem_append] at member
    rcases member with (first | sub) | later
    · exact armFrameEnterNoReads _ _ _ _ first
    · rw [List.mem_singleton.mp sub]
      rfl
    · exact wrapperNoRead_events (ops := setup) (by decide +kernel) _ _ later
  rw [startTrace,prologue,decodedEvents_append,List.map_append,replayReady_append]
  refine ⟨noReads,?_⟩
  rw [run_append]
  apply keccakReadyWithReads
  intro e member p read marked
  have shape : decodedEvents testTag (configured s) =
      instructionObservation testTag[0] (configured s) ::
        decodedEvents (testTag.drop 1) (execInstWithSvc noSyscalls testTag[0] (configured s)) := rfl
  change e ∈ decodedEvents testTag (configured s) at member
  rw [shape,List.mem_cons] at member
  rcases member with rfl | later
  · change p ∈ [(configured s).readReg64 .x20 + 0#64 + BitVec.ofNat 64 0] at read
    obtain rfl := List.mem_singleton.mp read
    rw [c.config.input,c.saved.input,BitVec.add_zero] at marked ⊢
    exact replayWritten_iff.mpr (.inl (key 0 (by decide) marked))
  · rw [wrapperNoRead_events (ops := testTag.drop 1) (by decide +kernel) _ _ later] at read
    exact False.elim (List.not_mem_nil read)

theorem range_access (c : Invocation b s)
    (key : availableSpan paint known (inputBuffer s).base 33)
    (table : availableSpan paint known (modulusTable b).base 104) :
    ReplayReady paint known ((rangeTrace s).map observationAccesses) := by
  apply coordinate_reads
  · rw [c.dispatched.regs.input]
    exact take_span key 1 32 (by decide)
  · rw [c.dispatched.regs.pool]
    exact fun j fit => table j (by omega)

end Discv5.ENRDecode.ARM64.Curve
