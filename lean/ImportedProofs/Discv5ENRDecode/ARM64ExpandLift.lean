import ImportedProofs.Discv5ENRDecode.ARM64CurveObserved
import ImportedProofs.Discv5ENRDecode.ARM64ExpandResult

namespace Discv5.ENRDecode.ARM64.Expand

open Arm64
open Crypto.Baseline (Region)
open Crypto.Secp256k1 Crypto.Secp256k1.Decompress.ARM64
open Crypto.Secp256k1.ModPow.ARM64 (wrapperCode multiplierCode)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid disjoint_subsets)

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open Crypto.ARM64.Imported (InstructionObservation runDecoded caller_region_contains_offset)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append saveCode save_code_events frameEnterEvents)
open Crypto.Poly1305.ARM64 (callerEnter)
open Crypto.Secp256k1.ModPow.ARM64 (mask_aligned)
open Crypto.HMACSHA256 (stackRegion_aligned)
open Curve (after take_span)

variable {b : BitVec 64} {s u : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}

structure Data (mark : BitVec 64 → Bool) (known : BitVec 64 → Prop) (b : BitVec 64) (s : State) : Prop where
  key : availableSpan mark known (inputBuffer s).base 33
  code : availableSpan mark known b 7056

theorem Loan.data (h : Loan s) : Data (paint s) (fun _ => False) s.pc (staged s) := by
  constructor
  · intro i fit marked
    have clear := h.key_clear (caller_region_contains_offset _ h.input.valid i fit)
    exact Bool.false_ne_true (clear.symm.trans marked)
  · intro i fit marked
    have clear := h.image_clear (caller_region_contains_offset _ h.code.reading.valid i fit)
    exact Bool.false_ne_true (clear.symm.trans marked)

theorem Data.later (d : Data mark known b s) (tr : List InstructionObservation) :
    Data mark (after known tr) b s :=
  ⟨availableSpan_after d.key _,availableSpan_after d.code _⟩

theorem Data.lift (d : Data mark known b s) (c : Invocation b s) :
    Curve.Data mark known (liftBase b) (liftedEntry s) := by
  constructor
  · rw [c.lift_ready.1.lift_geometry.2.1]
    exact d.key
  · change availableSpan _ _ (modulusTable b).base 104
    rw [prime_slice]
    exact take_span d.code 6656 104 (by decide)
  · change availableSpan _ _ (sevenTable b).base 32
    rw [seven_slice]
    exact take_span d.code 6960 32 (by decide)
  · change availableSpan _ _ (exponentTable b).base 32
    rw [root_slice]
    exact take_span d.code 7024 32 (by decide)

theorem save_trace (c : Invocation b s) :
    decodedEvents (saveCode 96#64) s = frameEnterEvents s.pc s.sp 96#64 := by
  apply save_code_events
  · exact beq_iff_eq.mpr (mask_aligned s.sp c.stackAlignment)
  · exact mask_aligned _ (stackRegion_aligned s.sp 96 c.stackAlignment (by decide)
      (by have := c.stackAvailable; omega))
  · intro i
    rw [← saved_base]
    exact Crypto.ARM64.Imported.caller_region_write _ _ c.saved_valid
      (fun p h => c.stackWrite.write p (c.saved_inside p h))
      _ _ (by change _ ≤ 96; have := i.isLt; omega)

theorem frame_in (c : Invocation b s) (e : InstructionObservation)
    (he : e ∈ frameEnterEvents s.pc s.sp 96#64) : e ∈ liftEvents s := by
  rw [liftEvents,startTrace,prologue,decodedEvents_append,enter,callerEnter,
    decodedEvents_append,save_trace c]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he))

theorem child_no_reads (k : Child) (s : State) :
    ∀ e ∈ k.events s, (observationAccesses e).reads = [] := by
  intro e member
  rcases List.mem_append.mp member with arg | call
  · exact wrapperNoRead_events (ops := k.arguments) (by cases k <;> decide +kernel) _ _ arg
  · rw [List.mem_singleton.mp call]
    cases k <;> rfl

theorem start_access (c : Invocation b s) (mark : BitVec 64 → Bool) (known : BitVec 64 → Prop) :
    ReplayReady mark known ((liftEvents s).map observationAccesses) := by
  apply keccakReadyNoReads
  intro e member
  rcases List.mem_append.mp member with beginPath | call
  · rw [startTrace,prologue,decodedEvents_append,enter,callerEnter,decodedEvents_append,save_trace c,
      List.mem_append,List.mem_append] at beginPath
    rcases beginPath with (first | sub) | later
    · exact armFrameEnterNoReads _ _ _ _ first
    · rw [List.mem_singleton.mp sub]
      rfl
    · exact wrapperNoRead_events (ops := setup) (by decide +kernel) _ _ later
  · exact child_no_reads _ _ _ call

theorem lift_access (c : Invocation b s) (d : Data mark known b s) (obs : LiftRun b s es) :
    ReplayReady mark known (es.map observationAccesses) ∧
    (LiftX.lift (inputBytes s) ≠ none → availableSpan mark (after known es) (projective s).base 96) := by
  obtain ⟨u,tr,path,observed,r,rfl⟩ := obs
  obtain ⟨ready,point⟩ := Curve.returned_access c.lift_invocation (d.lift c) observed path r
  rw [c.lift_ready.1.lift_geometry.2.2] at point
  refine ⟨ready,fun ok => point ?_⟩
  rw [c.input_eq]
  change (LiftX.lift (inputBytes s)).map PointAdd.encode ≠ none
  cases h : LiftX.lift (inputBytes s)
  · exact (ok h).elim
  · simp

end Discv5.ENRDecode.ARM64.Expand
