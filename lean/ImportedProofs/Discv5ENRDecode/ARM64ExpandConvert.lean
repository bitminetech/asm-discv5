import ImportedProofs.Discv5ENRDecode.ARM64ExpandLift
import ImportedProofs.Discv5ENRDecode.ARM64AffineTranscript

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


theorem convert (c : Invocation b s) (d : Data mark known b s)
    (path : LinkedExecution (imagesAt b) s es u) (r : Tested b s u) {q : PointMul.Point}
    (ok : LiftX.lift (inputBytes s) = some q)
    (point : availableSpan mark known (projective s).base 96) :
    ∃ t events, LinkedExecution (imagesAt b) u (affineEvents u ++ events) t ∧
      Converted b s t (Decompress.coordinates q) ∧ events.length ≤ affineBound ∧
      ReplayReady mark known ((affineEvents u ++ events).map observationAccesses) ∧
      availableSpan mark (after known (affineEvents u ++ events)) (coordinatesArea s).base 32 ∧
      availableSpan mark (after known (affineEvents u ++ events)) ((coordinatesArea s).base + 32#64) 32 := by
  have child := c.affine_invocation path r ok
  obtain ⟨_,src,dst⟩ := (c.affine_ready r ok).1.affine_geometry
  have data : Affine.Data mark (after known (affineEvents u)) (affineBase b) (affineEntry u) := by
    constructor
    · change availableSpan _ _ (PointAffine.ARM64.inputBuffer (affineEntry u)).base 96
      rw [src]
      exact availableSpan_after point _
    · change availableSpan _ _ (affineModulusTable b).base 104
      rw [affinePrime_slice]
      exact availableSpan_after (take_span d.code 6656 104 (by decide)) _
    · change availableSpan _ _ (affineExponentTable b).base 32
      rw [inverse_slice]
      exact availableSpan_after (take_span d.code 6992 32 (by decide)) _
  obtain ⟨t,events,run,result,bound,ready,x,y⟩ := Affine.execute child data
  rw [dst] at x y
  refine ⟨_,_,(c.affine_path path r ok).append (embed_affine run),
    c.converted r ok child result,bound,?_⟩
  unfold after
  rw [List.map_append,replayReady_append,replayWritten_append]
  exact ⟨⟨keccakReadyNoReads (child_no_reads .affine u),ready⟩,x,y⟩

end Discv5.ENRDecode.ARM64.Expand
