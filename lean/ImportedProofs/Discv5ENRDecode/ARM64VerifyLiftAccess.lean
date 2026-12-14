import ImportedProofs.Discv5ENRDecode.ARM64LiftCompleteAccess
import ImportedProofs.Secp256k1Verify.ARM64.Reject
import ImportedProofs.Discv5ENRDecode.ARM64CryptoObservedReplay
import ImportedProofs.Discv5ENRDecode.ARM64FrameAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents frameReturnEvents
  saveCode restoreCode save_code_events restore_code_events)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.P256.ModPow.ARM64 (address)
open Discv5.Imported.Secp256k1Verify.ARM64
open Discv5.MessageDecrypt.ARM64 (idle)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private theorem verifyEntryTrace {s : State} (admissible : Entry s) :
    decodedEvents entryCode s = frameEnterEvents s.pc s.sp 96#64 ++ decodedEvents setup (runDecoded (saveCode 96#64) s) := by
  have access := admissible.saveAccess
  change decodedEvents (saveCode 96#64 ++ setup) s = _
  rw [decodedEvents_append, save_code_events _ _ access.aligned access.frameAligned access.saved]

private theorem verifyEntryNoReads {s : State} (admissible : Entry s) :
    ∀ event ∈ decodedEvents entryCode s, (observationAccesses event).reads = [] := by
  intro event member
  rw [verifyEntryTrace admissible, List.mem_append] at member
  exact member.elim (armFrameEnterNoReads _ _ _ event)
    (wrapperNoRead_events (ops := setup) (by decide +kernel) _ event)

theorem verifyLiftReady {s out : State} {events : List InstructionObservation}
    (admissible : Entry s) (shape : hasLiftTrace s out events)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (childReady : ∀ child, events =
      (decodedEvents entryCode s ++ [instructionObservation liftCall (runDecoded entryCode s)]) ++ child →
      ReplayReady paint
        (replayWritten known ((decodedEvents entryCode s ++
          [instructionObservation liftCall (runDecoded entryCode s)]).map observationAccesses))
        (child.map observationAccesses)) :
    ReplayReady paint known (events.map observationAccesses) := by
  obtain ⟨child, trace, _, _⟩ := shape
  have ready := childReady child trace
  rw [trace, List.map_append, replayReady_append]
  refine ⟨keccakReadyNoReads ?_, ready⟩
  intro event listed
  rcases List.mem_append.mp listed with first | call
  · exact verifyEntryNoReads admissible event first
  · obtain rfl := List.mem_singleton.mp call
    exact wrapperNoRead_instruction (op := liftCall) (by decide) _

theorem verifyRestoreReady {s atExit : State} {before : List InstructionObservation}
    (admissible : Entry s) (sp : atExit.sp = s.sp - 928#64) (exit : ExitAccess atExit)
    (saved : ∀ event ∈ decodedEvents entryCode s, event ∈ before)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop) :
    ReplayReady paint (replayWritten known (before.map observationAccesses))
      ((decodedEvents leave atExit).map observationAccesses) := by
  have poppedSP : (popped atExit).sp = s.sp - 96#64 := by unfold popped; change atExit.sp + 832#64 = _; rw [sp]; bv_omega
  have align : (popped atExit).spAligned = true := beq_iff_eq.mpr exit.aligned
  have read (i : Fin 12) : (popped atExit).mem.canRead ((popped atExit).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true :=
    exit.readable i
  have exitTrace : decodedEvents leave atExit = [instructionObservation (address .sp .sp 832) atExit] ++
      frameReturnEvents (popped atExit).pc (s.sp - 96#64) 96#64
        ((popped atExit).mem.read64 ((popped atExit).sp + 8#64)) := by
    rw [show leave = [address .sp .sp 832] ++ restoreCode 96#64 from rfl, decodedEvents_append,
      pop_effect, restore_code_events _ _ align read, ← poppedSP]
    rfl
  apply keccakReadyWithReads
  intro event member a observed _
  rw [exitTrace, List.mem_append, List.mem_singleton] at member
  rcases member with rfl | restored
  · exact nomatch observed
  · obtain ⟨prior, stored, covered⟩ := armFrameReturnReads _ _ _ _ _ event restored a observed
    have entryStore : prior ∈ decodedEvents entryCode s := by
      rw [verifyEntryTrace admissible]
      exact List.mem_append_left _ stored
    exact replayWritten_iff.mpr (.inr ⟨observationAccesses prior,
      List.mem_map_of_mem (saved prior entryStore), covered⟩)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem verifyLiftEvidence {s lifted : State} {events : List InstructionObservation}
    (entryOk : Entry s) (shape : hasLiftTrace s lifted events)
    (returned : lifted.pc = s.pc + 0x40#64) (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (input : availableSpan paint known (s.readReg64 .x0) 33)
    (image : availableSpan paint known s.pc 0x1418) :
    ReplayReady paint known (events.map observationAccesses) ∧
    (lifted.readReg64 .x0 = 0#64 → ∀ i < 96, replayWritten known (events.map observationAccesses)
      (s.sp - 928#64 + BitVec.ofNat 64 i)) := by
  let child := liftState s
  let spine := decodedEvents entryCode s ++ [instructionObservation liftCall (runDecoded entryCode s)]
  have regs := entryOk.liftRegisters
  have returnPC : lifted.pc = child.readReg64 .lr := returned.trans regs.lr.symm
  obtain ⟨other, canonical, earlier, _, _, _, samePC, _, live, _, _, _⟩ :=
    Discv5.Imported.Secp256k1LiftX.ARM64.scheduled_first_return entryOk.liftEntry entryOk.liftContinuation
      (idle _) 0
  have shapeCopy := shape
  obtain ⟨trace, eq, scheduled, _⟩ := shape
  obtain ⟨_, same⟩ := Discv5.Imported.Secp256k1LiftX.ARM64.first_return_unique scheduled earlier
    returnPC samePC entryOk.liftContinuation
  have childRun := Discv5.MessageDecrypt.ARM64.LinkedSchedule.idle_execution scheduled (same.symm ▸ live)
  let afterHead := replayWritten known (spine.map observationAccesses)
  have inputSpan : availableSpan paint afterHead (child.readReg64 .x1) 33 := by
    rw [show child.readReg64 .x1 = s.readReg64 .x0 from regs.input]
    exact availableSpan_after input _
  have constSpan : availableSpan paint afterHead child.pc
      (Discv5.Imported.Secp256k1LiftX.ARM64.exponentOffset + 32) := by
    rw [show child.pc = s.pc + 0x320#64 from regs.pc]
    exact availableSpan_after (availableSpan_slice image 0x320 _ (by decide +kernel)) _
  obtain ⟨ready, writes⟩ := liftRetirementReady entryOk.liftEntry childRun returnPC entryOk.liftContinuation
    paint afterHead inputSpan constSpan
  constructor
  · apply verifyLiftReady entryOk shapeCopy paint known
    intro tail exactTrace
    have sameTail : trace = tail := List.append_cancel_left (eq.symm.trans exactTrace)
    exact sameTail ▸ ready
  · intro success i small
    rw [eq, List.map_append, replayWritten_append]
    have write := writes success i small
    have address : child.readReg64 .x0 + BitVec.ofNat 64 i =
        s.sp - 928#64 + BitVec.ofNat 64 i := by
      rw [show child.readReg64 .x0 = _ from regs.output, regs.stack]
    exact address ▸ write

theorem verifyDispatchEvidence {s out : State} {events : List InstructionObservation}
    (entry : Entry s) (shape : hasDispatchTrace s out events)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (key : availableSpan paint known (s.readReg64 .x0) 33)
    (image : availableSpan paint known s.pc 0x1418) :
    ReplayReady paint known (events.map observationAccesses) ∧
    (out.readReg64 .x0 = 0#64 → ∀ i < 96, replayWritten known (events.map observationAccesses)
      (s.sp - 928#64 + BitVec.ofNat 64 i)) := by
  obtain ⟨lifted, front, lift, rfl, _, pc, _, status⟩ := shape
  obtain ⟨ready, written⟩ := verifyLiftEvidence entry lift pc paint known key image
  rw [List.map_append, replayReady_append]
  constructor
  · refine ⟨ready, keccakReadyNoReads ?_⟩
    intro event member
    obtain rfl := List.mem_singleton.mp member
    exact wrapperNoRead_instruction (op := rejectGate) (by decide) _
  · intro success i small
    rw [← List.map_append]
    exact knownFromEarlier (first := front) (all := front ++ [instructionObservation rejectGate lifted])
      (fun e member => List.mem_append_left _ member) (written (status.trans success) i small)

theorem verifyDispatchContainsEntry {s out : State} {events : List InstructionObservation}
    (shape : hasDispatchTrace s out events) :
    ∀ event ∈ decodedEvents entryCode s, event ∈ events := by
  obtain ⟨_, _, ⟨child, lifted, _, _⟩, rfl, _, _, _, _⟩ := shape
  rw [lifted]
  exact fun event member => List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ member))

theorem verifyRejectReady {s out : State} {events : List InstructionObservation}
    (entry : Entry s) (shape : hasRejectedTrace s out events)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (key : availableSpan paint known (s.readReg64 .x0) 33)
    (image : availableSpan paint known s.pc 0x1418) :
    ReplayReady paint known (events.map observationAccesses) := by
  obtain ⟨atExit, front, dispatch, rfl, _, sp, _, exit, _⟩ := shape
  rw [List.map_append, replayReady_append]
  exact ⟨(verifyDispatchEvidence entry dispatch paint known key image).1,
    verifyRestoreReady entry sp exit (verifyDispatchContainsEntry dispatch) paint known⟩

end Discv5.ENRDecode.ARM64
