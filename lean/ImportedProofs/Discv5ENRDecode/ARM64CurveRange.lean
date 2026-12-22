import ImportedProofs.Discv5ENRDecode.ARM64CurveBlock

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
open Crypto.HMACSHA256.ARM64 (decodedEvents_append)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.PointLoad.ARM64 (loadCoordinate compareModulus)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)

theorem coordinate_reads (s : State)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (coordinate : availableSpan paint known (s.readReg64 .x20 + 1#64) 32)
    (table : availableSpan paint known (s.readReg64 .x28) 32) :
    ReplayReady paint known ((decodedEvents checkX s).map observationAccesses) := by
  let head := [coordinateAddress 1]
  let p := runDecoded head s
  let q := runDecoded loadCoordinate p
  let pair : List Instr := loadCoordinate.take 2
  let rev := loadCoordinate.drop 2
  have xReg : p.readReg64 .x15 = s.readReg64 .x20 + 1#64 := by
    change (s.writeReg64 .x15 (AddWithCarry64 (s.readReg64 .x20) 1 false).1).advancePC.readReg64 .x15 = _
    rw [addWithCarry64_add]
    rfl
  have tableReg : q.readReg64 .x28 = s.readReg64 .x28 := by
    have frame := decoded_register_frame (fun i => i == 28) (head ++ loadCoordinate) s (by decide +kernel)
    rw [run_append] at frame
    exact frame.regs 28#5 (by decide)
  have xReads : (decodedEvents loadCoordinate p).flatMap (fun e => (observationAccesses e).reads) =
      (keccakFrameSpan 0 32).map ((s.readReg64 .x20 + 1#64) + ·) := by
    have shape : loadCoordinate = pair ++ rev := rfl
    have load := pairedReadSpan p .x15 .x12 .x11 .x10 .x9 15#5 rfl (by decide +kernel)
    have zero : (decodedEvents rev (runDecoded pair p)).flatMap (fun e => (observationAccesses e).reads) = [] := rfl
    rw [shape, decodedEvents_append, List.flatMap_append, zero, List.append_nil]
    rw [xReg] at load
    exact load
  have tableReads : (decodedEvents readModulus q).flatMap (fun e => (observationAccesses e).reads) =
      (keccakFrameSpan 0 32).map ((s.readReg64 .x28) + ·) := by
    have read := pairedReadSpan q .x28 .x13 .x14 .x15 .x16 28#5 rfl (by decide +kernel)
    change (decodedEvents [.ldp .W64 false .x13 .x14 (.Offset .x28 0),
      .ldp .W64 false .x15 .x16 (.Offset .x28 16)] q).flatMap _ = _
    rw [read, tableReg]
  let tail := compareModulus ++ [xReject]
  have prelim : checkX = ((head ++ loadCoordinate) ++ readModulus) ++ tail := by
    rfl
  have trace : decodedEvents checkX s =
      ((decodedEvents head s ++ decodedEvents loadCoordinate p) ++
        decodedEvents readModulus q) ++ decodedEvents tail (runDecoded readModulus q) := by
    rw [prelim, decodedEvents_append, decodedEvents_append, decodedEvents_append,
      run_append, run_append]
    rfl
  rw [trace, List.map_append, replayReady_append]
  constructor
  · rw [List.map_append, replayReady_append]
    constructor
    · rw [List.map_append, replayReady_append]
      refine ⟨keccakReadyNoReads (wrapperNoRead_events (ops := head) (by decide +kernel) _), ?_⟩
      exact readyFromSpan _ _ _ _ xReads (availableSpan_after coordinate _)
    · exact readyFromSpan _ _ _ _ tableReads (availableSpan_after table _)
  · apply keccakReadyNoReads
    intro e event
    obtain ⟨i, fits, loc⟩ := List.mem_iff_getElem.mp event
    have small : i < 5 := fits
    rw [← loc]
    interval_cases i <;> rfl

end Discv5.ENRDecode.ARM64.Curve
