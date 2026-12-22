import ImportedProofs.Discv5ENRDecode.ARM64PointCopiesAccess
import ImportedProofs.Discv5ENRDecode.ARM64PointFrameAccess

namespace Discv5.ENRDecode.ARM64.PointBuffers

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents frameReturnEvents)
open Curve (after)

set_option maxRecDepth 18000
set_option maxHeartbeats 3200000

variable {s : State} {mark : BitVec 64 → Bool} {known : BitVec 64 → Prop}
  {es : List InstructionObservation}

theorem first (s : State) (x : availableSpan mark known (s.readReg64 .x0) 96) :
    let tr := decodedEvents (pointCopy96 .sp .x0 0 0) s
    ReplayReady mark known (tr.map observationAccesses) ∧
    availableSpan mark (after known tr) s.sp 96 := by
  have stable : StablePointCopyRegister .x0 := .inr ⟨0,rfl,rfl⟩
  obtain ⟨path,w⟩ := pointCopy96Ready s .sp .x0 0 0 (.inl rfl) stable (by decide) (by decide)
    mark known (by simpa using x)
  refine ⟨path,fun j hj _ => ?_⟩
  simpa using w j hj

theorem both (s : State) (x : availableSpan mark known (s.readReg64 .x0) 96)
    (y : availableSpan mark known (s.readReg64 .x1) 96) :
    let tr := decodedEvents (pointCopy96 .sp .x0 0 0 ++ pointCopy96 .sp .x1 96 0) s
    ReplayReady mark known (tr.map observationAccesses) ∧
    availableSpan mark (after known tr) s.sp 192 := by
  let u := runDecoded (pointCopy96 .sp .x0 0 0) s
  have stable : StablePointCopyRegister .x1 := .inr ⟨1,rfl,rfl⟩
  have src : u.readReg64 .x1 = s.readReg64 .x1 := pointCopy96Keeps stable _ _ _ _ _
  have dst : u.readReg64 .sp = s.sp := pointCopy96Keeps (.inl rfl) _ _ _ _ _
  obtain ⟨path,w⟩ := first s x
  obtain ⟨next,z⟩ := pointCopy96Ready u .sp .x1 96 0 (.inl rfl) stable (by decide) (by decide)
    mark (after known (decodedEvents (pointCopy96 .sp .x0 0 0) s))
    (by rw [src]; simpa using availableSpan_after y (List.map observationAccesses (decodedEvents (pointCopy96 .sp .x0 0 0) s)))
  rw [dst] at z
  dsimp only
  unfold after
  rw [decodedEvents_append,List.map_append,replayReady_append,replayWritten_append]
  exact ⟨⟨path,next⟩,availableSpan_join (availableSpan_after w _) (right := 96) (fun j hj _ => z j hj)⟩

theorem result (s : State)
    (a : availableSpan mark known (s.sp + 192#64) 32)
    (b : availableSpan mark known (s.sp + 224#64) 32)
    (c : availableSpan mark known (s.sp + 256#64) 32) :
    let tr := decodedEvents (pointCopy96 .x19 .sp 0 192) s
    ReplayReady mark known (tr.map observationAccesses) ∧
    availableSpan mark (after known tr) (s.readReg64 .x19) 96 := by
  have stable : StablePointCopyRegister .x19 := .inr ⟨19,rfl,rfl⟩
  obtain ⟨path,w⟩ := pointCopy96Ready s .x19 .sp 0 192 stable (.inl rfl) (by decide) (by decide)
    mark known (availableSpan_join (availableSpan_join a (by rw [BitVec.add_assoc]; exact b) (right := 32))
      (right := 32) (by rw [BitVec.add_assoc]; exact c))
  refine ⟨path,fun j hj _ => ?_⟩
  simpa using w j hj

end Discv5.ENRDecode.ARM64.PointBuffers
