import ImportedProofs.Discv5ENRDecode.ARM64CurveCall
import Proofs.ARM64.ImportedStackBound

namespace Discv5.ENRDecode.ARM64.Curve

open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Secp256k1.LiftX Crypto.Secp256k1.LiftX.ARM64

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

variable {b : BitVec 64} {s u v : State} {paint : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation} {i : CallIndex}

open Crypto.AES128CTR.ARM64 (instruction_register_frame)
open Crypto.HMACSHA256.ARM64 (decodedEvents_append)
open Crypto.ARM64.Imported
open Crypto.P256.ModPow.ARM64 (address)

theorem pairedReadSpan (s : State) (base lo hi left right : Reg) (r : BitVec 5)
    (baseGpr : base = .gpr r)
    (keeps : Crypto.AES128CTR.ARM64.preservesRegisters (fun i => i == r.toNat)
      (.ldp .W64 false lo hi (.Offset base 0)) = true) :
    List.flatMap (fun e => (observationAccesses e).reads)
      (decodedEvents [.ldp .W64 false lo hi (.Offset base 0), .ldp .W64 false left right (.Offset base 16)] s) = (keccakFrameSpan 0 32).map (s.readReg64 base + ·) := by
  let op : Instr := .ldp .W64 false lo hi (.Offset base 0)
  let next := execInstWithSvc noSyscalls op s
  have projected : next.readReg64 base = s.readReg64 base := by
    rw [baseGpr]
    exact (instruction_register_frame _ s op keeps).regs r (by simp)
  change (observationAccesses (instructionObservation (.ldp .W64 false lo hi (.Offset base 0)) s)).reads ++
    ((observationAccesses (instructionObservation (.ldp .W64 false left right (.Offset base 16)) next)).reads ++ []) = _
  simp [observationAccesses, instructionObservation, dataAccesses, evalAddrMode,
    accessBytes, keccakFrameSpan, projected, List.map_map, BitVec.add_assoc]
  rfl

theorem readyFromSpan {events : List InstructionObservation} (paint : BitVec 64 → Bool)
    (known : BitVec 64 → Prop) (start : BitVec 64) (width : Nat)
    (reads : events.flatMap (fun e => (observationAccesses e).reads) = (keccakFrameSpan 0 width).map (start + ·))
    (available : availableSpan paint known start width) : ReplayReady paint known (events.map observationAccesses) := by
  apply keccakReadyWithReads
  intro e member p read marked
  have observed : p ∈ events.flatMap (fun e => (observationAccesses e).reads) :=
    List.mem_flatMap.mpr ⟨e, member, read⟩
  rw [reads] at observed
  obtain ⟨offset, taken, rfl⟩ := List.mem_map.mp observed
  obtain ⟨i, fits, rfl⟩ := List.mem_map.mp taken
  change paint (start + (0#64 + BitVec.ofNat 64 i)) = true at marked
  change known (start + (0#64 + BitVec.ofNat 64 i))
  rw [BitVec.zero_add] at marked ⊢
  exact available i (List.mem_range.mp fits) marked

private theorem squareRead {s : State} (off : BitVec 12) (lo hi l h : Reg)
    (holds : Crypto.AES128CTR.ARM64.preservesRegisters (fun i => i == 15)
      (.ldp .W64 false lo hi (.Offset .x15 0)) = true)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (source : availableSpan paint known (s.sp + off.zeroExtend 64) 32) :
    ReplayReady paint known ((decodedEvents [address .x15 .sp off,
      .ldp .W64 false lo hi (.Offset .x15 0), .ldp .W64 false l h (.Offset .x15 16)] s).map observationAccesses) := by
  let head : List Instr := [address .x15 .sp off]
  let loads : List Instr := [.ldp .W64 false lo hi (.Offset .x15 0), .ldp .W64 false l h (.Offset .x15 16)]
  let atLoads := runDecoded head s
  have pointer : atLoads.readReg64 .x15 = s.sp + off.zeroExtend 64 := by
    change (s.writeReg64 .x15 (AddWithCarry64 s.sp (off.zeroExtend 64) false).1).advancePC.readReg64 .x15 = _
    rw [addWithCarry64_add]
    rfl
  change ReplayReady paint known ((decodedEvents (head ++ loads) s).map observationAccesses)
  rw [decodedEvents_append, List.map_append, replayReady_append]
  refine ⟨keccakReadyNoReads (wrapperNoRead_events (ops := head) rfl _), ?_⟩
  have accesses := pairedReadSpan atLoads .x15 lo hi l h 15#5 rfl holds
  rw [pointer] at accesses
  exact readyFromSpan _ _ _ _ accesses (availableSpan_after source _)

private theorem stableStack {code : List Instr} (check : code.all stackPreservingInstruction = true) (s : State) :
    (runDecoded code s).sp = s.sp := by
  induction code generalizing s with
  | nil => rfl
  | cons op rest recur =>
    simp only [List.all_cons, Bool.and_eq_true] at check
    exact (recur check.2 (execInstWithSvc noSyscalls op s)).trans (stack_preserving_sp op s check.1)

theorem liftSquareCheckReady (s : State) (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (square : availableSpan paint known (s.sp + 96#64) 32)
    (rhs : availableSpan paint known (s.sp + 32#64) 32) :
    ReplayReady paint known ((decodedEvents (phaseCode .root) s).map observationAccesses) := by
  let first := compareOutput.take 3
  let second := (compareOutput.drop 3).take 3
  let tail := compareOutput.drop 6 ++ [compareResult]
  have shape : (phaseCode .root) = (first ++ second) ++ tail := by decide +kernel
  rw [shape, decodedEvents_append, decodedEvents_append, List.map_append, replayReady_append]
  constructor
  · rw [List.map_append, replayReady_append]
    constructor
    · exact squareRead 96 .x9 .x10 .x11 .x12 (by decide +kernel) paint known square
    · have knownRHS : availableSpan paint (replayWritten known ((decodedEvents first s).map observationAccesses))
          ((runDecoded first s).sp + (32#12).zeroExtend 64) 32 := by
        rw [stableStack (code := first) (by decide +kernel)]
        exact availableSpan_after rhs _
      exact squareRead 32 .x13 .x14 .x15 .x16 (by decide +kernel) paint _ knownRHS
  · exact keccakReadyNoReads (wrapperNoRead_events (ops := tail) (by decide +kernel) _)

theorem parityReadReady (s : State) (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (available : availableSpan paint known (s.sp + 96#64) 8) :
    ReplayReady paint known ((decodedEvents (phaseCode .parity) s).map observationAccesses) := by
  apply keccakReadyWithReads
  intro e member a read marked
  have count : (decodedEvents (phaseCode .parity) s).length = 3 := rfl
  obtain ⟨i, fits, loc⟩ := List.mem_iff_getElem.mp member
  have less : i < 3 := count ▸ fits
  rw [← loc] at read
  interval_cases i
  · change a ∈ (List.range 8).map (fun j => s.sp + 96#64 + BitVec.ofNat 64 j) at read
    obtain ⟨j, small, rfl⟩ := List.mem_map.mp read
    exact available j (List.mem_range.mp small) marked
  · exact nomatch read
  · exact nomatch read

end Discv5.ENRDecode.ARM64.Curve
