import ImportedProofs.Discv5ENRDecode.ARM64PointMulLoopAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append saveCode enter_code frameEnterEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModPow.ARM64 (copyWords)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.ChaCha20.ARM64 (execute)
open Discv5.Imported.Secp256k1PointMul.ARM64

set_option maxRecDepth 20000
set_option maxHeartbeats 7500000

attribute [local irreducible] runDecoded

private theorem pointMulCaptureReady {base : BitVec 64} (inv : Invocation base)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (sourceReady : availableSpan paint known (source inv.cpu).base 96) :
    let trace := decodedEvents captureEntry inv.cpu
    ReplayReady paint known (trace.map observationAccesses) ∧
    (∀ ev ∈ frameEnterEvents inv.cpu.pc inv.cpu.sp 96#64, ev ∈ trace) ∧
    availableSpan paint (replayWritten known (trace.map observationAccesses)) (basePoint inv.cpu).base 96 := by
  let openCode := saveCode 96#64 ++ setup
  let opened := openedState inv.cpu
  let openTrace := decodedEvents openCode inv.cpu
  have frameAligned := Discv5.Imported.Secp256k1PointAdd.ARM64.stack_alignment _ inv.stackAligned
  have writes (i : Fin 12) : inv.cpu.mem.canWrite (inv.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [← spill_base]
    exact caller_region_write _ _ (spill_valid inv.stackValid)
      (fun p hp => inv.stackWrite p (spill_inside inv.stackValid p hp)) _ _
      (by have := i.isLt; change 8 * i.val + 8 ≤ 96; omega)
  have model : runDecoded openCode inv.cpu = opened := by
    rw [run_append]
    exact congrArg (runDecoded setup) (enter_code _ _ inv.stackAligned frameAligned writes)
  obtain ⟨start, saved⟩ := pointFrameEntryReady inv.stackAligned frameAligned writes (by decide +kernel) paint known
    (setup := setup)
  obtain ⟨_, openedProperties⟩ := open_invocation inv
  have stable : StablePointCopyRegister .x2 := .inr ⟨2#5, rfl, by decide⟩
  have ready : availableSpan paint (replayWritten known (openTrace.map observationAccesses))
      (opened.readReg64 .x2 + BitVec.ofNat 64 0) 96 := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, openedProperties.srcAt]
    exact availableSpan_after sourceReady _
  obtain ⟨copiedReady, wrote⟩ := pointCopy96Ready opened .sp .x2 192 0 (.inl rfl) stable (by decide)
    (by decide) paint _ ready
  let copied := decodedEvents (pointCopy96 .sp .x2 192 0) opened
  have traceEq : decodedEvents captureEntry inv.cpu = openTrace ++ copied := by
    rw [show captureEntry = openCode ++ pointCopy96 .sp .x2 192 0 from by
      simp only [captureEntry, pointCopy96, List.append_assoc]; rfl, decodedEvents_append, model]
  change ReplayReady paint known ((decodedEvents captureEntry inv.cpu).map observationAccesses) ∧ _
  rw [traceEq]
  refine ⟨by rw [List.map_append, replayReady_append]; exact ⟨start, copiedReady⟩,
    fun e member => List.mem_append_left _ (saved e member), ?_⟩
  intro i inside _
  rw [List.map_append, replayWritten_append, local_base]
  change replayWritten _ _ (coreSP inv.cpu + 192#64 + BitVec.ofNat 64 i)
  rw [← openedProperties.active.stackAt]
  exact wrote i inside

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

private theorem initializePointReady (s : State) (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (one : availableSpan paint known (s.readReg64 .x28 + 40#64) 32) :
    let trace := decodedEvents infinityCode s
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
  have beforeCounter : infinityCode = ((clearX ++ setY) ++ clearZ) ++ [counter] := by
    simp only [List.append_assoc]
    rfl
  change ReplayReady paint known ((decodedEvents infinityCode s).map observationAccesses) ∧ _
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

theorem pointMulEntryReady {base : BitVec 64} (inv : Invocation base) (paint : BitVec 64 → Bool)
    (known : BitVec 64 → Prop) (sourceReady : availableSpan paint known (source inv.cpu).base 96)
    (scalarReady : availableSpan paint known (scalar inv.cpu).base 32)
    (tableReady : availableSpan paint known (modulus base).base 72)
    (constantReady : availableSpan paint known (b3 base).base 32) :
    let trace := entryEvents inv.cpu
    ReplayReady paint known (trace.map observationAccesses) ∧
    (∀ ev ∈ frameEnterEvents inv.cpu.pc inv.cpu.sp 96#64, ev ∈ trace) ∧
    PointMulRoundOperands inv paint (replayWritten known (trace.map observationAccesses)) := by
  obtain ⟨first, spilled, point⟩ := pointMulCaptureReady inv paint known sourceReady
  obtain ⟨_, captured, _⟩ := capture_base inv
  let capture := decodedEvents captureEntry inv.cpu
  let afterCapture := runDecoded captureEntry inv.cpu
  let init := decodedEvents infinityCode afterCapture
  have one : availableSpan paint (replayWritten known (capture.map observationAccesses))
      (afterCapture.readReg64 .x28 + 40#64) 32 := by
    rw [captured.modAt]
    exact availableSpan_after (availableSpan_slice tableReady 40 32 (by decide)) _
  obtain ⟨initReady, acc⟩ := initializePointReady afterCapture paint _ one
  change ReplayReady paint known ((capture ++ init).map observationAccesses) ∧
    (∀ ev ∈ frameEnterEvents inv.cpu.pc inv.cpu.sp 96#64, ev ∈ capture ++ init) ∧
    PointMulRoundOperands inv paint (replayWritten known ((capture ++ init).map observationAccesses))
  simp only [List.map_append, replayReady_append, replayWritten_append]
  refine ⟨⟨first, initReady⟩, fun e member => List.mem_append_left _ (spilled e member),
    ⟨?_, availableSpan_after point _, ?_, ?_, ?_⟩⟩
  · rw [captured.active.stackAt] at acc
    simpa [local_base, Local.offset, coreSP] using acc
  · exact availableSpan_after (availableSpan_after scalarReady _) _
  · have first40 := availableSpan_slice tableReady 0 40 (by decide)
    exact availableSpan_after (availableSpan_after first40 _) _
  · exact availableSpan_after (availableSpan_after constantReady _) _

end Discv5.ENRDecode.ARM64
