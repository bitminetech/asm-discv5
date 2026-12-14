import ImportedProofs.Discv5ENRDecode.ARM64AffineCompleteAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.Imported.Secp256k1Decompress.ARM64
open Discv5.Imported.Secp256k1LiftX (liftX)

private theorem beyondProgram (program : Program) (pc : BitVec 64)
    (past : program.code.length ≤ (pc - program.base).toNat) : program.fetch pc = none := by
  unfold Program.fetch Program.readWordOff
  rw [List.drop_eq_nil_of_le past]
  split <;> try rfl
  split <;> rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in

private theorem affineOutside (s : State) (routine : Discv5.Imported.Secp256k1PointAffine.ARM64.Image) :
    (Discv5.Imported.Secp256k1PointAffine.ARM64.images (affineState s).pc routine).fetch
      ((affineState s).readReg64 .lr) = none := by
  have regs := prepare_affine s
  apply beyondProgram
  have delta (a b c d : BitVec 64) : a + b - (a + c + d) = b - (c + d) := by bv_omega
  cases routine with
  | affine =>
    change (Discv5.Imported.Secp256k1PointAffine.ARM64.affineImage 0).code.length ≤
      ((affineState s).readReg64 .lr - (affineState s).pc).toNat
    rw [regs.lr, regs.pc]
    rw [show s.pc + 12#64 - (s.pc + 0x13f8#64) = 12#64 - 0x13f8#64 by bv_omega]
    decide +kernel
  | exponentiate =>
    change 216 ≤ ((affineState s).readReg64 .lr - ((affineState s).pc + 0xc0#64)).toNat
    rw [regs.lr, regs.pc, delta]
    decide +kernel
  | multiply =>
    change 872 ≤ ((affineState s).readReg64 .lr - Crypto.P256.ModPow.ARM64.multiplyBase
      (Discv5.Imported.Secp256k1PointAffine.ARM64.powBase (affineState s).pc)).toNat
    rw [Discv5.Imported.Secp256k1PointAffine.ARM64.multiply_base]
    change 872 ≤ ((affineState s).readReg64 .lr - ((affineState s).pc + 0x1a0#64)).toNat
    rw [regs.lr, regs.pc, delta]
    decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem decompressAffineEvidence {s out : State} {events : List InstructionObservation}
    (entryOk : Entry s) (shape : hasAffineTrace s out events)
    (ret : out.pc = s.pc + 0x44#64) (live : out.status = .Running) (stack : out.sp = s.sp - 256#64)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (input : availableSpan paint known (s.readReg64 .x0) 33)
    (image : availableSpan paint known s.pc 0x1b88) :
    ReplayReady paint known (events.map observationAccesses) ∧
    ∀ i < 64, replayWritten known (events.map observationAccesses)
      (out.sp + 96#64 + BitVec.ofNat 64 i) := by
  obtain ⟨staged, dispatchTrace, affineTrace, dispatch, rfl, stagePC, stageSP, _, zero, admit, scheduled⟩ := shape
  obtain ⟨lifted, liftTrace, lift, rfl, _, liftPC, _, liftZero⟩ := dispatch
  obtain ⟨liftReady, liftWritten⟩ := decompressLiftEvidence entryOk lift liftPC paint known input image
  let gate := [instructionObservation rejectGate lifted]
  let opening := liftTrace ++ gate ++ affinePrefixEvents staged
  let afterOpening := replayWritten known (opening.map observationAccesses)
  let child := affineState staged
  have childRegs := prepare_affine staged
  have childPC : child.pc = s.pc + 0x1430#64 := by
    rw [show child.pc = _ from childRegs.pc, stagePC, BitVec.add_assoc]
    rfl
  have returned : out.pc = child.readReg64 .lr := by
    rw [ret, show child.readReg64 .lr = _ from childRegs.lr, stagePC, BitVec.add_assoc]
    rfl
  have initialized : availableSpan paint afterOpening (child.readReg64 .x1) 96 := by
    intro i small _
    rw [show child.readReg64 .x1 = _ from childRegs.input, stageSP]
    exact knownFromEarlier (first := liftTrace) (all := opening)
      (fun e listed => List.mem_append_left _ (List.mem_append_left _ listed))
      (liftWritten (liftZero.trans zero) i small)
  have affineTable : availableSpan paint afterOpening
      (child.pc + BitVec.ofNat 64 Discv5.Imported.Secp256k1PointAffine.ARM64.modulusOffset) 72 := by
    rw [childPC, BitVec.add_assoc]
    exact availableSpan_after (availableSpan_slice image 0x19f8 72 (by decide +kernel)) _
  have affineExponent : availableSpan paint afterOpening
      (child.pc + BitVec.ofNat 64 Discv5.Imported.Secp256k1PointAffine.ARM64.exponentOffset) 32 := by
    rw [childPC, BitVec.add_assoc]
    exact availableSpan_after (availableSpan_slice image 0x1b48 32 (by decide +kernel)) _
  obtain ⟨affineReady, wrote⟩ := affineRetirementReady admit scheduled returned live
    (affineOutside staged) paint afterOpening initialized affineTable affineExponent
  change ReplayReady paint known ((opening ++ affineTrace).map observationAccesses) ∧ _
  constructor
  · rw [List.map_append, replayReady_append]
    refine ⟨?_, affineReady⟩
    change ReplayReady paint known (((liftTrace ++ gate) ++ affinePrefixEvents staged).map observationAccesses)
    rw [List.map_append, replayReady_append]
    refine ⟨?_, ?_⟩
    · rw [List.map_append, replayReady_append]
      refine ⟨liftReady, keccakReadyNoReads ?_⟩
      intro e listed
      obtain rfl := List.mem_singleton.mp listed
      exact wrapperNoRead_instruction (op := rejectGate) (by decide) _
    · apply keccakReadyNoReads
      intro e listed
      rw [affinePrefixEvents, List.mem_append, List.mem_singleton] at listed
      rcases listed with before | rfl
      · exact wrapperNoRead_events (ops := prepareAffine) (by decide +kernel) _ e before
      · exact wrapperNoRead_instruction (op := affineBranch) (by decide) _
  · intro i small
    change replayWritten known ((opening ++ affineTrace).map observationAccesses) _
    rw [List.map_append, replayWritten_append, stack, ← stageSP, ← show child.readReg64 .x0 = _ from childRegs.output]
    exact wrote i small

theorem decompressSerialReady {s out : State} {events : List InstructionObservation}
    (entryOk : Entry s) (shape : hasSerialTrace s out events)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (input : availableSpan paint known (s.readReg64 .x0) 33)
    (image : availableSpan paint known s.pc 0x1b88) :
    ReplayReady paint known (events.map observationAccesses) := by
  cases which : liftX (inputTag s) (inputX s) with
  | none =>
    have rejection : hasRejectedTrace s out events := by simpa only [hasSerialTrace, which] using shape
    exact decompressRejectReady entryOk rejection paint known (fun _ _ trace pc =>
      (decompressLiftEvidence entryOk trace pc paint known input image).1)
  | some point =>
    have accepted : hasAcceptedTrace s out events := by simpa only [hasSerialTrace, which] using shape
    exact decompressAcceptReady entryOk accepted paint known (fun _ _ trace pc live sp =>
      decompressAffineEvidence entryOk trace pc live sp paint known input image)

end Discv5.ENRDecode.ARM64
