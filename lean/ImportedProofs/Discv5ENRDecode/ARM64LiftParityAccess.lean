import ImportedProofs.Discv5ENRDecode.ARM64LiftBodyAccess
import ImportedProofs.Secp256k1LiftX.ARM64.CorrectSign
import Proofs.ARM64.ImportedStackBound

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModPow.ARM64 (address)
open Discv5.Imported.Secp256k1LiftX.ARM64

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
    ReplayReady paint known ((decodedEvents Block.checkRoot.ops s).map observationAccesses) := by
  let first := compareSquare.take 3
  let second := (compareSquare.drop 3).take 3
  let tail := compareSquare.drop 6 ++ [rejectSquare]
  have shape : Block.checkRoot.ops = (first ++ second) ++ tail := by decide +kernel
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

private theorem parityReadReady (s : State) (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (available : availableSpan paint known (s.sp + 96#64) 8) :
    ReplayReady paint known ((decodedEvents readParity s ++
      [instructionObservation parityTest (runDecoded readParity s)]).map observationAccesses) := by
  apply keccakReadyWithReads
  intro e member a read marked
  have count : (decodedEvents readParity s ++ [instructionObservation parityTest (runDecoded readParity s)]).length = 3 := rfl
  obtain ⟨i, fits, loc⟩ := List.mem_iff_getElem.mp member
  have less : i < 3 := count ▸ fits
  rw [← loc] at read
  interval_cases i
  · change a ∈ (List.range 8).map (fun j => s.sp + 96#64 + BitVec.ofNat 64 j) at read
    obtain ⟨j, small, rfl⟩ := List.mem_map.mp read
    exact available j (List.mem_range.mp small) marked
  · exact nomatch read
  · exact nomatch read

theorem squareSlotAddress (initial s : State) (regs : WorkingRegisters initial s) :
    (LimbSlot.scratch.region initial).base = s.sp + 96#64 ∧
    (LimbSlot.radicand.region initial).base = s.sp + 32#64 := by
  rw [regs.stack]
  constructor
  · change initial.sp - 448#64 + 256#64 = _
    bv_omega
  · change initial.sp - 448#64 + 192#64 = _
    bv_omega

attribute [local irreducible] afterSquareGate preparedParity decodedParity Call.fieldEvents

set_option maxRecDepth 12000 in
theorem liftParityReady {initial gate : State} (body : CheckedBody initial gate)
    (stages : ParityStages initial gate) (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (square : availableSpan paint known (LimbSlot.scratch.region initial).base 32)
    (rhs : availableSpan paint known (LimbSlot.radicand.region initial).base 32)
    (candidate : availableSpan paint known (LimbSlot.candidate.region initial).base 32)
    (table : availableSpan paint known (LimbSlot.prime.region initial).base 40) :
    ReplayReady paint known ((parityEvents gate).map observationAccesses) := by
  let checked := decodedEvents Block.checkRoot.ops gate
  let wroteOne := decodedEvents LocalStore.one.setup (afterSquareGate gate)
  let decode := Call.decodeY.fieldEvents .mul (preparedParity gate)
  let tested := decodedEvents readParity (decodedParity gate) ++
    [instructionObservation parityTest (runDecoded readParity (decodedParity gate))]
  have slots := squareSlotAddress initial gate body.resources.registers
  have check := liftSquareCheckReady gate paint known (slots.1 ▸ square) (slots.2 ▸ rhs)
  let afterCheck := replayWritten known (checked.map observationAccesses)
  let afterOne := replayWritten known ((checked ++ wroteOne).map observationAccesses)
  let afterDecode := replayWritten known ((checked ++ wroteOne ++ decode).map observationAccesses)
  have written := liftLocalStoreAccess .one (afterSquareGate gate) paint afterCheck
  have oneAddr : (LimbSlot.one.region initial).base = (afterSquareGate gate).sp + LocalStore.one.slot := by
    rw [body.gate.stack, body.resources.registers.stack]
    change initial.sp - 448#64 + 288#64 = initial.sp - 288#64 + 128#64
    bv_omega
  have one : availableSpan paint afterOne (LimbSlot.one.region initial).base 32 := by
    intro i small _
    change replayWritten known ((checked ++ wroteOne).map observationAccesses) _
    rw [List.map_append, replayWritten_append, oneAddr]
    exact written.2 i small
  obtain ⟨decodeReady, decodedWrites⟩ := liftFieldReady .decodeY .mul stages.stored.pc stages.stored.fields.registers
    paint afterOne (availableSpan_after candidate _) one (availableSpan_after table _)
  have decodedAddr := (squareSlotAddress initial (decodedParity gate) stages.decoded.resource.registers).1
  have parity : availableSpan paint afterDecode ((decodedParity gate).sp + 96#64) 8 := by
    intro i small _
    change replayWritten known ((checked ++ wroteOne ++ decode).map observationAccesses) _
    rw [List.map_append, replayWritten_append, ← decodedAddr]
    exact decodedWrites i (by omega)
  change ReplayReady paint known ((checked ++ wroteOne ++ decode ++ tested).map observationAccesses)
  rw [List.map_append, replayReady_append]
  refine ⟨?_, parityReadReady _ _ _ parity⟩
  rw [List.map_append, replayReady_append]
  refine ⟨?_, decodeReady⟩
  rw [List.map_append, replayReady_append]
  exact ⟨check, written.1⟩

theorem liftSignReady {initial gate before : State} (parity : ParityReady initial gate before)
    (stages : SignStages initial before) (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (candidate : availableSpan paint known (LimbSlot.candidate.region initial).base 32)
    (table : availableSpan paint known (LimbSlot.prime.region initial).base 32) :
    ReplayReady paint known ((signEvents initial before).map observationAccesses) := by
  classical
  unfold signEvents
  by_cases same : matchingParity initial
  · rw [if_pos same]
    trivial
  · rw [if_neg same, List.map_append, replayReady_append]
    have stored := stages.zeroed same
    have wrote := liftLocalStoreAccess .zero before paint known
    refine ⟨wrote.1, ?_⟩
    have zero : availableSpan paint (replayWritten known ((decodedEvents LocalStore.zero.setup before).map
          observationAccesses)) (LimbSlot.zero.region initial).base 32 := by
      intro i small _
      rw [show (LimbSlot.zero.region initial).base = before.sp + LocalStore.zero.slot from
        LocalStore.zero.destination_address parity.fields.registers]
      exact wrote.2 i small
    exact (liftFieldReady .negateY .sub stored.pc stored.fields.registers paint _ zero
      (availableSpan_after candidate _) (availableSpan_after table _)).1

end Discv5.ENRDecode.ARM64
