import ImportedProofs.Discv5ENRDecode.ARM64ExpandPublish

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


theorem exit_ready (c : Invocation b s) (path : LinkedExecution (imagesAt b) s es u)
    (r : Result b s u) (included : ∀ e ∈ liftEvents s, e ∈ es)
    (mark : BitVec 64 → Bool) (known : BitVec 64 → Prop) :
    ReplayReady mark (after known es) ((leaveTrace u).map observationAccesses) := by
  unfold leaveTrace
  rw [(c.restore path r).2]
  apply keccakReadyWithReads
  intro e member a read _
  rcases List.mem_cons.mp member with rfl | later
  · exact False.elim (List.not_mem_nil read)
  · have stack : u.sp + 160#64 = s.sp - 96#64 := by rw [r.stack,local_base]; bv_omega
    rw [stack] at later
    obtain ⟨prior,recorded,wrote⟩ := armFrameReturnReads s.pc _ _ _ _ _ later a read
    exact replayWritten_iff.mpr (.inr ⟨_,List.mem_map_of_mem (included _ (frame_in c prior recorded)),wrote⟩)

theorem front_ready (c : Invocation b s) (d : Data mark known b s)
    (obs : LiftRun b s es) (u : State) :
    let tr := (liftEvents s ++ es) ++ gateTrace u
    ReplayReady mark known (tr.map observationAccesses) ∧
    (LiftX.lift (inputBytes s) ≠ none → availableSpan mark (after known tr) (projective s).base 96) := by
  obtain ⟨ready,point⟩ := lift_access c (d.later (liftEvents s)) obs
  dsimp only
  unfold after
  simp only [List.map_append,replayReady_append,replayWritten_append]
  exact ⟨⟨⟨start_access c _ _,ready⟩,keccakReadyNoReads
    (wrapperNoRead_events (ops := gateCode) (by decide +kernel) _)⟩,
    fun h => availableSpan_after (point h) _⟩

theorem concat {a b : List InstructionObservation}
    (ha : ReplayReady mark known (a.map observationAccesses))
    (hb : ReplayReady mark (after known a) (b.map observationAccesses)) :
    ReplayReady mark known ((a ++ b).map observationAccesses) := by
  rw [List.map_append,replayReady_append]
  exact ⟨ha,hb⟩

end Discv5.ENRDecode.ARM64.Expand
