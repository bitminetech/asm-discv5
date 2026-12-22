import ImportedProofs.Discv5ENRDecode.ARM64PointMulCycle

namespace Discv5.ENRDecode.ARM64.PointMul

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.Secp256k1.PointMul Crypto.Secp256k1.PointMul.ARM64
open Curve (after take_span)

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

variable {b : BitVec 64} {s t u : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}

open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Secp256k1.ModPow.ARM64 (copyWords)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.ChaCha20.ARM64 (execute)

private def clearPointCoordinate (offset : Nat) : List Instr :=
  [.stp .W64 .xzr .xzr (.Offset .sp (BitVec.ofNat 64 offset)),
   .stp .W64 .xzr .xzr (.Offset .sp (BitVec.ofNat 64 (offset + 16)))]

private theorem clearPointStack (s : State) (off : BitVec 64) :
    (execute (.stp .W64 .xzr .xzr (.Offset .sp off)) s).sp = s.sp := by
  simp [execute, execInstWithSvc, execStp, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, State.setMem, State.setStatus, State.advancePC]
  split <;> (first | rfl | split <;> rfl)

private theorem clearPointWritten (s : State) (offset : Nat) (known : BitVec 64 → Prop) :
    ∀ i < 32, replayWritten known ((decodedEvents (clearPointCoordinate offset) s).map observationAccesses)
      (s.sp + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
  have covers : ((decodedEvents (clearPointCoordinate offset) s).flatMap
      fun e => (observationAccesses e).writes) =
      (keccakFrameSpan 0 32).map ((s.sp + BitVec.ofNat 64 offset) + ·) := by
    have kept : (execInstWithSvc noSyscalls (.stp .W64 .xzr .xzr
        (.Offset .sp (BitVec.ofNat 64 offset))) s).readReg64 .sp = s.sp :=
      clearPointStack s _
    simp [clearPointCoordinate, decodedEvents, observationAccesses, instructionObservation, dataAccesses,
      evalAddrMode, accessBytes, keccakFrameSpan, kept, List.map_map, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  intro i small
  have member := List.mem_map_of_mem (f := ((s.sp + BitVec.ofNat 64 offset) + ·))
    (List.mem_map_of_mem (f := fun j => 0#64 + BitVec.ofNat 64 j) (List.mem_range.mpr small))
  change s.sp + BitVec.ofNat 64 offset + (0#64 + BitVec.ofNat 64 i) ∈ (keccakFrameSpan 0 32).map ((s.sp + BitVec.ofNat 64 offset) + ·) at member
  rw [BitVec.zero_add, ← covers] at member
  obtain ⟨e, prior, found⟩ := List.mem_flatMap.mp member
  exact replayWritten_iff.mpr (.inr ⟨observationAccesses e, List.mem_map_of_mem prior, found⟩)

private theorem clearPointReady (s : State) (offset : Nat) (paint : BitVec 64 → Bool)
    (known : BitVec 64 → Prop) :
    ReplayReady paint known ((decodedEvents (clearPointCoordinate offset) s).map observationAccesses) :=
  keccakReadyNoReads (fun e h =>
    wrapperNoRead_events (ops := clearPointCoordinate offset) rfl s e h)

theorem initializePointReady (s : State) (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (one : availableSpan paint known (s.readReg64 .x28 + 40#64) 32) :
    let trace := decodedEvents seed s
    ReplayReady paint known (trace.map observationAccesses) ∧
      availableSpan paint (replayWritten known (trace.map observationAccesses)) s.sp 96 := by
  let clearX := clearPointCoordinate 0
  let setY := copyWords .sp .x28 32 40
  let clearZ := clearPointCoordinate 64
  let counter : Instr := .moveWide .W64 .MOVZ .x21 255 0
  let afterX := runDecoded clearX s
  let afterY := runDecoded setY afterX
  let afterZ := runDecoded clearZ afterY
  let x := decodedEvents clearX s
  let y := decodedEvents setY afterX
  let z := decodedEvents clearZ afterY
  let c := decodedEvents [counter] afterZ
  have keptX : afterX.readReg64 .x28 = s.readReg64 .x28 :=
    (decoded_register_frame (· == 28) clearX s (by decide +kernel)).regs 28#5 rfl
  have spX : afterX.sp = s.sp := by
    unfold afterX clearX clearPointCoordinate
    change (runDecoded [Instr.stp .W64 .xzr .xzr (.Offset .sp 0#64), Instr.stp .W64 .xzr .xzr (.Offset .sp 16#64)] s).sp = s.sp
    rw [show [Instr.stp .W64 .xzr .xzr (.Offset .sp 0#64), Instr.stp .W64 .xzr .xzr (.Offset .sp 16#64)] =
      [Instr.stp .W64 .xzr .xzr (.Offset .sp 0#64)] ++ [Instr.stp .W64 .xzr .xzr (.Offset .sp 16#64)] by rfl, run_append]
    simp only [runDecoded]
    change (execute _ (execute _ s)).sp = s.sp
    rw [clearPointStack, clearPointStack]
  have spY : afterY.sp = s.sp := (pointCopyStack afterX .sp .x28 32 40).trans spX
  have oneReady : availableSpan paint (replayWritten known (x.map observationAccesses))
      (afterX.readReg64 .x28 + (40#12).zeroExtend 64) 32 := by
    rw [keptX]
    exact availableSpan_after one _
  obtain ⟨middle, wroteY⟩ := powCopyReady afterX .sp .x28 32 40 (by decide) paint _ oneReady
  have beforeCounter : seed = ((clearX ++ setY) ++ clearZ) ++ [counter] := by
    simp only [List.append_assoc]
    rfl
  change ReplayReady paint known ((decodedEvents seed s).map observationAccesses) ∧ _
  rw [beforeCounter, decodedEvents_append, decodedEvents_append, decodedEvents_append, run_append, run_append, run_append]
  change ReplayReady paint known ((((x ++ y) ++ z) ++ c).map observationAccesses) ∧ _
  simp only [List.map_append, replayReady_append, replayWritten_append]
  refine ⟨⟨⟨⟨clearPointReady s 0 paint known, middle⟩,
    clearPointReady afterY 64 paint _⟩, ?_⟩, ?_⟩
  · apply keccakReadyNoReads
    exact fun e h => wrapperNoRead_events (ops := [counter]) (by decide) _ e h
  · have first : availableSpan paint (replayWritten known (x.map observationAccesses)) s.sp 32 := by
      intro i small _
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using clearPointWritten s 0 known i small
    have second : availableSpan paint (replayWritten (replayWritten known (x.map observationAccesses))
        (y.map observationAccesses)) (s.sp + 32#64) 32 := by
      intro i small _
      rw [← spX]
      exact wroteY i small
    have third : availableSpan paint (replayWritten (replayWritten (replayWritten known
        (x.map observationAccesses)) (y.map observationAccesses)) (z.map observationAccesses))
        (s.sp + 64#64) 32 := by
      intro i small _
      rw [← spY]
      exact clearPointWritten afterY 64 _ i small
    exact availableSpan_after (availableSpan_join
      (availableSpan_after (availableSpan_join (availableSpan_after first _) second) _) third) _

end Discv5.ENRDecode.ARM64.PointMul
