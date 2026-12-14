import ImportedProofs.Discv5ENRDecode.ARM64DecompressAccess
import ImportedProofs.Discv5ENRDecode.ARM64LiftCompleteAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Imported.Secp256k1Decompress.ARM64
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.MessageDecrypt.ARM64 (idle)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem decompressLiftEvidence {s lifted : State} {events : List InstructionObservation}
    (entryOk : Entry s) (shape : hasLiftTrace s lifted events)
    (returned : lifted.pc = s.pc + 0x34#64) (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (input : availableSpan paint known (s.readReg64 .x0) 33)
    (image : availableSpan paint known s.pc 0x1b88) :
    ReplayReady paint known (events.map observationAccesses) ∧
    (lifted.readReg64 .x0 = 0#64 → ∀ i < 96, replayWritten known (events.map observationAccesses)
      (s.sp - 256#64 + BitVec.ofNat 64 i)) := by
  let child := liftState s
  let spine := decodedEvents entry s ++ [instructionObservation liftCall (runDecoded entry s)]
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
    rw [show child.pc = s.pc + 0xad0#64 from regs.pc]
    exact availableSpan_after (availableSpan_slice image 0xad0 _ (by decide +kernel)) _
  obtain ⟨ready, writes⟩ := liftRetirementReady entryOk.liftEntry childRun returnPC entryOk.liftContinuation
    paint afterHead inputSpan constSpan
  constructor
  · apply decompressLiftReady entryOk shapeCopy paint known
    intro tail exactTrace
    have sameTail : trace = tail := List.append_cancel_left (eq.symm.trans exactTrace)
    exact sameTail ▸ ready
  · intro success i small
    rw [eq, List.map_append, replayWritten_append]
    have write := writes success i small
    have address : child.readReg64 .x0 + BitVec.ofNat 64 i =
        s.sp - 256#64 + BitVec.ofNat 64 i := by
      rw [show child.readReg64 .x0 = _ from regs.output, regs.stack]
    exact address ▸ write

end Discv5.ENRDecode.ARM64
