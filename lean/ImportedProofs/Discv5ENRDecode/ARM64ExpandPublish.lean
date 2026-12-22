import ImportedProofs.Discv5ENRDecode.ARM64ExpandStore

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


theorem published {v : State} (dest : u.readReg64 .x20 = (outputBuffer s).base)
    (next : v.readReg64 .x20 = (outputBuffer s).base) (i : Nat) (fit : i < 64) :
    ∃ e ∈ storeTrace false u ++ storeTrace true v,
      (outputBuffer s).base + BitVec.ofNat 64 i ∈ (observationAccesses e).writes := by
  by_cases low : i < 32
  · obtain ⟨e,mem,w⟩ := coordinateWrite u .x i low
    refine ⟨e,List.mem_append_left _ mem,?_⟩
    simpa only [dest,show Coordinate.x.offset = 0#64 from rfl,BitVec.add_zero] using w
  · obtain ⟨e,mem,w⟩ := coordinateWrite v .y (i - 32) (by omega)
    refine ⟨e,List.mem_append_right _ mem,?_⟩
    rw [next,show Coordinate.y.offset = BitVec.ofNat 64 32 from rfl,BitVec.add_assoc,
      ← BitVec.ofNat_add,show 32 + (i - 32) = i by omega] at w
    exact w

theorem load_ready (y : Bool) (u : State)
    (input : availableSpan mark known (u.sp + BitVec.ofNat 64 (if y then 128 else 96)) 32) :
    ReplayReady mark known ((storeTrace y u).map observationAccesses) := by
  cases y
  · rw [storeTrace,store_x,Coordinate.code,decodedEvents_append,List.map_append,replayReady_append]
    exact ⟨Curve.readyFromSpan _ _ _ _ (coordinateLoads u 96 (.inl rfl)) input,
      keccakReadyNoReads (wrapperNoRead_events (ops := storeCoordinate .x20) (by decide +kernel) _)⟩
  · have code : storeCode true = loadCoordinate 128 ++ ([Crypto.P256.ModPow.ARM64.address .x15 .x20 32] ++
        storeCoordinate .x15) := rfl
    rw [storeTrace,code,decodedEvents_append,List.map_append,replayReady_append]
    exact ⟨Curve.readyFromSpan _ _ _ _ (coordinateLoads u 128 (.inr rfl)) input,
      keccakReadyNoReads (wrapperNoRead_events (ops := [Crypto.P256.ModPow.ARM64.address .x15 .x20 32] ++
        storeCoordinate .x15) (by decide +kernel) _)⟩

theorem serialize_ready (c : Invocation b s) (path : LinkedExecution (imagesAt b) s es u)
    {xy} (r : Converted b s u xy)
    (x : availableSpan mark known (coordinatesArea s).base 32)
    (y : availableSpan mark known ((coordinatesArea s).base + 32#64) 32) :
    ReplayReady mark known ((serializeTrace u).map observationAccesses) ∧
    ∀ i < 64, ∃ e ∈ serializeTrace u,
      (outputBuffer s).base + BitVec.ofNat 64 i ∈ (observationAccesses e).writes := by
  have pos := (c.write_path path false ⟨r.pc,r.stack,r.destination,r.live⟩).2.pos
  have low : u.sp + 96#64 = (coordinatesArea s).base := by
    rw [r.stack]
    unfold coordinatesArea localsArea regionSlice
    rw [BitVec.add_assoc]
    rfl
  have high : (store false u).sp + 128#64 = (coordinatesArea s).base + 32#64 := by
    rw [pos.stack,← low,r.stack,BitVec.add_assoc]
    rfl
  rw [← low] at x
  rw [← high] at y
  constructor
  · simp only [serializeTrace,List.map_append,replayReady_append]
    exact ⟨⟨load_ready false _ x,load_ready true _ (availableSpan_after y _)⟩,
      keccakReadyNoReads (wrapperNoRead_events (ops := endCode) (by decide +kernel) _)⟩
  · intro i fit
    obtain ⟨e,mem,w⟩ := published r.destination pos.destination i fit
    exact ⟨e,List.mem_append_left _ mem,w⟩

end Discv5.ENRDecode.ARM64.Expand
