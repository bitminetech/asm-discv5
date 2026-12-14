import ImportedProofs.Discv5ENRDecode.ARM64LiftParityAccess
import ImportedProofs.Secp256k1LiftX.ARM64.SuccessPath

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents frameReturnEvents
  saveCode restoreCode save_code_events restore_code_events)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (decoded_register_frame nativeSaved)
open Crypto.X25519.Mul.ARM64 (movz)
open Discv5.Imported.Secp256k1LiftX.ARM64

theorem liftRestoreReady (s atExit : State) (saved : SaveAccess s) (exit : ExitAccess atExit)
    (sp : atExit.sp = s.sp - 288#64) (before : List InstructionObservation)
    (entryEvents : ∀ e ∈ decodedEvents Block.tag.ops s, e ∈ before)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop) :
    ReplayReady paint (replayWritten known (before.map observationAccesses))
      ((decodedEvents Block.leave.ops atExit).map observationAccesses) := by
  let popped := execute pop atExit
  have poppedSP : popped.sp = atExit.sp + 192#64 := by unfold popped; rw [pop_effect]
  have savedSP : popped.sp = s.sp - 96#64 := by rw [poppedSP, sp]; bv_omega
  have align : popped.spAligned = true := by
    change (popped.sp &&& 15#64 == 0#64) = true
    rw [poppedSP, exit.aligned]
    rfl
  have reads (i : Fin 12) : popped.mem.canRead (popped.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    have same : popped.mem = atExit.mem := by unfold popped; rw [pop_effect]
    rw [same, poppedSP]
    exact exit.readable i
  have trace : decodedEvents Block.leave.ops atExit = [instructionObservation pop atExit] ++
      frameReturnEvents popped.pc (s.sp - 96#64) 96#64 (popped.mem.read64 (popped.sp + 8#64)) := by
    rw [leave_code, decodedEvents_append]
    change [instructionObservation pop atExit] ++ decodedEvents (restoreCode 96#64) popped = _
    rw [restore_code_events _ _ align reads]
    exact congrArg (fun stack => [instructionObservation pop atExit] ++
      frameReturnEvents popped.pc stack 96#64 (popped.mem.read64 (popped.sp + 8#64))) savedSP
  apply keccakReadyWithReads
  intro e member a read _
  rw [trace, List.mem_append, List.mem_singleton] at member
  rcases member with rfl | later
  · exact nomatch read
  · obtain ⟨prior, included, wrote⟩ := armFrameReturnReads _ _ _ _ _ e later a read
    have inEntry : prior ∈ decodedEvents Block.tag.ops s := by
      rw [tag_code]
      simp only [decodedEvents_append]
      have frame : decodedEvents (saveCode 96) s = frameEnterEvents s.pc s.sp 96 :=
        save_code_events _ _ saved.aligned saved.frameAligned saved.saved
      rw [frame]
      exact List.mem_append_left _ (List.mem_append_left _ included)
    exact replayWritten_iff.mpr (.inr ⟨_, List.mem_map_of_mem (entryEvents prior inEntry), wrote⟩)

attribute [local irreducible] afterTag afterPublish

theorem liftPublishReady {initial atPublish : State} (regs : WorkingRegisters initial atPublish)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (candidate : availableSpan paint known (LimbSlot.candidate.region initial).base 32)
    (one : availableSpan paint known (LimbSlot.montgomeryOne.region initial).base 32) :
    ReplayReady paint known ((decodedEvents Block.publish.ops atPublish).map observationAccesses) ∧
    ∀ i < 64, replayWritten known ((decodedEvents Block.publish.ops atPublish).map observationAccesses)
      ((LimbSlot.pointY.region initial).base + BitVec.ofNat 64 i) := by
  let y := decodedEvents copyY atPublish
  let afterY := runDecoded copyY atPublish
  let z := decodedEvents copyZ afterY
  let status := decodedEvents [movz .x0 0] (runDecoded copyZ afterY)
  have trace : decodedEvents Block.publish.ops atPublish = (y ++ z) ++ status := by
    rw [publish_code, decodedEvents_append, decodedEvents_append, run_append]
  have yAddr : (LimbSlot.candidate.region initial).base = atPublish.sp + 64#64 := by
    rw [regs.stack]
    change initial.sp - 448#64 + 224#64 = _
    bv_omega
  have zAddr : (LimbSlot.montgomeryOne.region initial).base = atPublish.readReg64 .x28 + 40#64 := by
    rw [regs.table]
    change initial.pc + BitVec.ofNat 64 (modulusOffset + 40) =
      initial.pc + BitVec.ofNat 64 modulusOffset + 40#64
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have copyYReady := powCopyReady atPublish .x19 .sp 32 64 (by decide) paint known (yAddr ▸ candidate)
  have framed := decoded_register_frame nativeSaved copyY atPublish (by decide +kernel)
  have keptTable : afterY.readReg64 .x28 = atPublish.readReg64 .x28 := framed.regs 28#5 (by decide)
  have keptDst : afterY.readReg64 .x19 = atPublish.readReg64 .x19 := framed.regs 19#5 (by decide)
  have knownZ : availableSpan paint (replayWritten known (y.map observationAccesses))
      (afterY.readReg64 .x28 + (40#12).zeroExtend 64) 32 := by
    rw [keptTable]
    exact availableSpan_after (zAddr ▸ one) _
  have copyZReady := powCopyReady afterY .x19 .x28 64 40 (by decide) paint
    (replayWritten known (y.map observationAccesses)) knownZ
  have outputY : (LimbSlot.pointY.region initial).base = atPublish.readReg64 .x19 + 32#64 := by
    rw [regs.output]
    rfl
  rw [trace]
  constructor
  · rw [List.map_append, replayReady_append]
    refine ⟨?_, keccakReadyNoReads (wrapperNoRead_events (ops := [movz .x0 0]) (by decide) _)⟩
    rw [List.map_append, replayReady_append]
    exact ⟨copyYReady.1, copyZReady.1⟩
  · intro i small
    rw [outputY]
    by_cases first : i < 32
    · exact knownFromEarlier (fun e member => List.mem_append_left status (List.mem_append_left z member))
        (copyYReady.2 i first)
    · apply knownFromEarlier (first := y ++ z) (fun e member => List.mem_append_left status member)
      rw [List.map_append, replayWritten_append]
      have published := copyZReady.2 (i - 32) (by omega)
      change replayWritten _ _ (afterY.readReg64 .x19 + 64#64 + BitVec.ofNat 64 (i - 32)) at published
      rw [keptDst] at published
      have addr : atPublish.readReg64 .x19 + 32#64 + BitVec.ofNat 64 i =
          atPublish.readReg64 .x19 + 64#64 + BitVec.ofNat 64 (i - 32) := by
        have eq : i = 32 + (i - 32) := by omega
        conv_lhs => rw [eq]
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc (atPublish.readReg64 .x19)]
        rfl
      rw [addr]
      exact published

theorem liftBodyEntryEvents {s : State} (trace : CheckedTrace s) :
    ∀ e ∈ decodedEvents Block.tag.ops s, e ∈ trace.events := by
  intro e member
  unfold CheckedTrace.events
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ member))))

attribute [local irreducible] CheckedTrace.events CheckedTrace.output AcceptedTrace.finishing
attribute [local irreducible] decodedParity afterParity parityEvents signEvents

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem liftAcceptedReady {s : State} (entry : LiftEntry s) (trace : AcceptedTrace s)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (input : availableSpan paint known (s.readReg64 .x1) 33)
    (image : availableSpan paint known s.pc (exponentOffset + 32)) :
    ReplayReady paint known (trace.events.map observationAccesses) ∧
    ∀ i < 96, replayWritten known (trace.events.map observationAccesses)
      (s.readReg64 .x0 + BitVec.ofNat 64 i) := by
  let body := trace.bodyTrace.events
  let gate := trace.bodyTrace.output
  let parity := parityEvents gate
  let atSign := afterParity (decodedParity gate)
  let sign := signEvents s atSign
  let publish := decodedEvents Block.publish.ops trace.finishing
  let leave := decodedEvents Block.leave.ops (afterPublish trace.finishing)
  let afterBody := replayWritten known (body.map observationAccesses)
  let afterParity := replayWritten known ((body ++ parity).map observationAccesses)
  let afterSign := replayWritten known ((body ++ parity ++ sign).map observationAccesses)
  obtain ⟨bodyReady, pointX, radicand, candidate, square⟩ := liftCheckedBodyReady entry trace.bodyTrace paint known input image
  have table : availableSpan paint known (LimbSlot.prime.region s).base 40 :=
    availableSpan_slice image modulusOffset 40 (by decide +kernel)
  have candidateKnown : availableSpan paint afterBody (LimbSlot.candidate.region s).base 32 :=
    fun i small _ => candidate i small
  have parityReady := liftParityReady trace.body trace.parityStages paint afterBody
    (fun i small _ => square i small) (fun i small _ => radicand i small) candidateKnown
    (availableSpan_after table _)
  have atSignCandidate : availableSpan paint afterParity (LimbSlot.candidate.region s).base 32 := by
    change availableSpan paint (replayWritten known ((body ++ parity).map observationAccesses)) _ _
    rw [List.map_append, replayWritten_append]
    exact availableSpan_after candidateKnown _
  have table32 : availableSpan paint known (LimbSlot.prime.region s).base 32 := fun i small => table i (by omega)
  have signReady := liftSignReady trace.parity trace.signStages paint afterParity
    atSignCandidate (availableSpan_after table32 _)
  have finalCandidate : availableSpan paint afterSign (LimbSlot.candidate.region s).base 32 := by
    change availableSpan paint (replayWritten known ((body ++ parity ++ sign).map observationAccesses)) _ _
    rw [List.map_append, replayWritten_append]
    exact availableSpan_after atSignCandidate _
  have one : availableSpan paint known (LimbSlot.montgomeryOne.region s).base 32 :=
    availableSpan_slice image (modulusOffset + 40) 32 (by decide +kernel)
  have finished : WorkingRegisters s trace.finishing := by
    unfold AcceptedTrace.finishing
    exact trace.corrected.fields.registers
  obtain ⟨publishReady, wroteYZ⟩ := liftPublishReady finished paint afterSign finalCandidate (availableSpan_after one _)
  have final : PublishedReturn s.pc s trace.finishing := by
    unfold AcceptedTrace.finishing
    exact trace.final
  have finalStack : (afterPublish trace.finishing).sp = s.sp - 288#64 :=
    final.published.stack.trans finished.stack
  have exitReady := liftRestoreReady s (afterPublish trace.finishing) entry.entryGeometry.prefix.stackWrites
    final.exitAccess finalStack (body ++ parity ++ sign ++ publish)
    (fun e member => List.mem_append_left publish (List.mem_append_left sign
        (List.mem_append_left parity (liftBodyEntryEvents trace.bodyTrace e member)))) paint known
  have traceEq : trace.events = body ++ parity ++ sign ++ (publish ++ leave) := rfl
  rw [traceEq, ← List.append_assoc (body ++ parity ++ sign)]
  constructor
  · rw [List.map_append, replayReady_append]
    refine ⟨?_, exitReady⟩
    rw [List.map_append, replayReady_append]
    refine ⟨?_, publishReady⟩
    rw [List.map_append, replayReady_append]
    refine ⟨?_, signReady⟩
    rw [List.map_append, replayReady_append]
    exact ⟨bodyReady, parityReady⟩
  · intro i small
    by_cases first : i < 32
    · apply knownFromEarlier (first := body)
        (fun e member => List.mem_append_left leave (List.mem_append_left publish
          (List.mem_append_left sign (List.mem_append_left parity member))))
      have start : (LimbSlot.pointX.region s).base = s.readReg64 .x0 := by
        change (s.readReg64 .x0 + 0#64) = _
        rw [BitVec.add_zero]
      exact start ▸ pointX i first
    · apply knownFromEarlier (first := body ++ parity ++ sign ++ publish)
        (fun e member => List.mem_append_left leave member)
      rw [List.map_append, replayWritten_append]
      have addr : (LimbSlot.pointY.region s).base + BitVec.ofNat 64 (i - 32) =
          s.readReg64 .x0 + BitVec.ofNat 64 i := by
        change s.readReg64 .x0 + 32#64 + BitVec.ofNat 64 (i - 32) = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 + (i - 32) = i by omega]
      exact addr ▸ wroteYZ (i - 32) (by omega)

end Discv5.ENRDecode.ARM64
