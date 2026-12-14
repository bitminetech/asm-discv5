import ImportedProofs.Discv5ENRDecode.ARM64PointAddSerialAccess
import ImportedProofs.Discv5ENRDecode.ARM64PointDoubleSerialAccess
import ImportedProofs.Discv5ENRDecode.ARM64PointMulSelectAccess
import ImportedProofs.Secp256k1PointMul.ARM64.Loop

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.Imported.Secp256k1PointMul.ARM64

set_option maxRecDepth 20000
set_option maxHeartbeats 7500000

structure PointMulRoundOperands {base : BitVec 64} (inv : Invocation base)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop) : Prop where
  accumulator : availableSpan paint known (accumulator inv.cpu).base 96
  sourcePoint : availableSpan paint known (basePoint inv.cpu).base 96
  scalarInput : availableSpan paint known (scalar inv.cpu).base 32
  modulusRecord : availableSpan paint known (fieldModulus base).base 40
  curveConstant : availableSpan paint known (b3 base).base 32

theorem PointMulRoundOperands.after {base : BitVec 64} {inv : Invocation base} {paint : BitVec 64 → Bool}
    {known : BitVec 64 → Prop} (operands : PointMulRoundOperands inv paint known) (events : List InstructionObservation) :
    PointMulRoundOperands inv paint (replayWritten known (events.map observationAccesses)) :=
  ⟨availableSpan_after operands.accumulator _, availableSpan_after operands.sourcePoint _,
    availableSpan_after operands.scalarInput _, availableSpan_after operands.modulusRecord _,
    availableSpan_after operands.curveConstant _⟩

private theorem callPreludeReady (args : List Instr) (jump : Instr)
    (argsPure : args.all wrapperNoRead = true) (jumpPure : wrapperNoRead jump = true)
    (s : State) (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop) :
    ReplayReady paint known ((prefixEvents args jump s).map observationAccesses) := by
  apply keccakReadyNoReads
  intro event member
  rcases List.mem_append.mp member with included | last
  · exact wrapperNoRead_events argsPure _ _ included
  · obtain rfl := List.mem_singleton.mp last
    exact wrapperNoRead_instruction jumpPure _

attribute [local irreducible] runDecoded

theorem pointMulRoundReady {base : BitVec 64} {inv : Invocation base} {s out : State} {i : Fin 256}
    {events : List InstructionObservation} (entry : RoundState inv s (i.val + 1))
    (step : RoundTrace (s := s) inv i events out) (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (operands : PointMulRoundOperands inv paint known) :
    ReplayReady paint known (events.map observationAccesses) := by
  obtain ⟨doubled, added, twiceTrace, plusTrace, dReady, aReady, d, a, kept, selection, _, rfl⟩ := step.phases
  obtain ⟨smallD, doublePath⟩ := d.observed
  obtain ⟨smallA, addPath⟩ := a.observed
  let doublePrelude := prefixEvents doubleArguments doubleJump s
  let addPrelude := prefixEvents addArguments addJump doubled
  let beforeAdd := (doublePrelude ++ twiceTrace) ++ addPrelude
  let beforeMask := beforeAdd ++ plusTrace
  let beforeSelect := beforeMask ++ maskEvents added
  let firstKnown := replayWritten known (doublePrelude.map observationAccesses)
  let doubleKnown := replayWritten firstKnown (twiceTrace.map observationAccesses)
  let addKnown := replayWritten doubleKnown (addPrelude.map observationAccesses)
  let maskKnown := replayWritten addKnown (plusTrace.map observationAccesses)
  let selectKnown := replayWritten maskKnown ((maskEvents added).map observationAccesses)
  let afterFirst := operands.after doublePrelude
  let afterDouble := afterFirst.after twiceTrace
  let next := afterDouble.after addPrelude
  let afterAdd := next.after plusTrace
  let afterMask := afterAdd.after (maskEvents added)
  have doubleSource : availableSpan paint firstKnown
      (Discv5.Imported.Secp256k1PointDouble.ARM64.source (doubleInvocation dReady).cpu).base 96 := by
    change availableSpan paint _ (Discv5.Imported.Secp256k1PointDouble.ARM64.source
      (view (doubleScope base (doubleEntry s)) (doubleEntry s))).base 96
    rw [dReady.viewSrc]
    exact afterFirst.accumulator
  have doubleTable : availableSpan paint firstKnown (Discv5.Imported.Secp256k1PointDouble.ARM64.modulus (doubleBase base)).base 40 := by
    rw [double_modulus]
    exact afterFirst.modulusRecord
  have doubleConstant : availableSpan paint firstKnown (Discv5.Imported.Secp256k1PointDouble.ARM64.b3 (doubleBase base)).base 32 := by
    rw [double_b3]
    exact afterFirst.curveConstant
  have doubleReady := (pointDoubleSerialReady doublePath paint _ doubleSource doubleTable doubleConstant).1
  have addSource (which : Discv5.Imported.Secp256k1PointAdd.ARM64.Input) :
      availableSpan paint addKnown
      (Discv5.Imported.Secp256k1PointAdd.ARM64.source (addInvocation aReady).cpu which).base 96 := by
    change availableSpan paint _ (Discv5.Imported.Secp256k1PointAdd.ARM64.source (view (addScope base (addEntry doubled))
      (addEntry doubled)) which).base 96
    rw [aReady.viewSrc]
    cases which
    · exact next.accumulator
    · exact next.sourcePoint
  have addTable : availableSpan paint addKnown (Discv5.Imported.Secp256k1PointAdd.ARM64.modulus (addBase base)).base 40 := by
    rw [add_modulus]
    exact next.modulusRecord
  obtain ⟨addReady, candidateWritten⟩ := pointAddSerialReady addPath paint _ (addSource .first) (addSource .second)
    addTable next.curveConstant
  have chosenScalar := kept.scalar.trans entry.scalar
  have chosenIndex : added.readReg64 .x21 = BitVec.ofNat 64 i.val := by
    rw [kept.counter]
    rcases entry.counter with count | impossible
    · simpa only [Nat.add_sub_cancel] using count
    · omega
  have maskNative := execute_mask inv a.active a.pc i chosenScalar chosenIndex
    (scalar_at_limb inv a.active chosenScalar i)
  have maskReady : ReplayReady paint maskKnown ((maskEvents added).map observationAccesses) := by
    apply pointMulMaskReady i chosenIndex
    rw [chosenScalar]
    exact afterAdd.scalarInput
  let selected := runDecoded maskCode added
  have acc : (accumulator inv.cpu).base = selected.sp := by
    rw [local_base, show selected.sp = _ from maskNative.1.stack, a.active.stackAt]
    simp [coreSP, Local.offset]
  have cand : (candidate inv.cpu).base = selected.sp + 96#64 := by
    rw [local_base, show selected.sp = _ from maskNative.1.stack, a.active.stackAt]
    rfl
  have accReady : availableSpan paint selectKnown selected.sp 96 := by
    rw [← acc]
    exact afterMask.accumulator
  have rightReady : availableSpan paint selectKnown (selected.sp + 96#64) 96 := by
    rw [← cand]
    have dst : Discv5.Imported.Secp256k1PointAdd.ARM64.destination (addInvocation aReady).cpu = candidate inv.cpu :=
      aReady.viewDst
    intro j inside _
    rw [← dst]
    exact replayWritten_iff.mpr (.inl (candidateWritten j inside))
  have selects := pointMulSelectReady selection 12 (by decide) paint _ accReady rightReady
  change ReplayReady paint known (((beforeSelect ++ selectEvents selected 12) ++
    decodedEvents roundLatchCode (selectPrefix selected 12)).map observationAccesses)
  change ReplayReady paint known ((doublePrelude ++ twiceTrace ++ addPrelude ++ plusTrace ++
    maskEvents added ++ selectEvents selected 12 ++
    decodedEvents roundLatchCode (selectPrefix selected 12)).map observationAccesses)
  simp only [List.map_append, replayReady_append, replayWritten_append]
  exact ⟨⟨⟨⟨⟨⟨callPreludeReady doubleArguments doubleJump (by decide) (by decide) s paint known,
    doubleReady⟩, callPreludeReady addArguments addJump (by decide) (by decide) doubled paint _⟩,
    addReady⟩, maskReady⟩, selects⟩, keccakReadyNoReads (wrapperNoRead_events (by decide) _)⟩

theorem pointMulLoopReady {base : BitVec 64} {inv : Invocation base} {s out : State} {n : Nat}
    {events : List InstructionObservation} (loop : LoopTrace inv n s events out)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (operands : PointMulRoundOperands inv paint known) :
    ReplayReady paint known (events.map observationAccesses) := by
  induction loop generalizing known with
  | nil => exact True.intro
  | step fits entry round tail ih =>
    rw [List.map_append, replayReady_append]
    exact ⟨pointMulRoundReady entry round paint known operands, ih _ (operands.after _)⟩

end Discv5.ENRDecode.ARM64
