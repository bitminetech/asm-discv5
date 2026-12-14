import ImportedProofs.Discv5ENRDecode.ARM64KeccakZeroAccess
import Proofs.Keccak256.ARM64Call

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Keccak256.ARM64 (Execution prologue initializeCode runRoundCode zeroStateCode
  CallEntry frameBase prologue_effect)

theorem splitKeccakExecution {base : BitVec 64} {s out : State} {one two : List Instr}
    {events : List InstructionObservation} (path : Execution base s (one ++ two) events out) :
    ∃ before after, events = before ++ after ∧
      Execution base s one before (runRoundCode one s) ∧
      Execution base (runRoundCode one s) two after out := by
  induction one generalizing s events with
  | nil =>
      cases path with
      | nil _ running => exact ⟨[], [], rfl, .nil _ running, .nil _ running⟩
      | step running fetched tail => exact ⟨[], _, rfl, .nil _ running, .step running fetched tail⟩
  | cons op ops ih =>
      cases path with
      | step running fetched tail =>
          obtain ⟨before, after, rfl, first, second⟩ := ih tail
          exact ⟨_ :: before, after, rfl, .step running fetched first, second⟩

private theorem prologueAccess {base : BitVec 64} {s out : State} {events : List InstructionObservation}
    (path : Execution base s prologue events out) :
    (events.flatMap fun event => (observationAccesses event).reads) =
      (keccakFrameSpan 8 16).map (s.readReg64 .x0 + ·) := by
  unfold prologue at path
  cases path with
  | step _ _ path =>
    cases path with
    | step _ _ path =>
      cases path with
      | step _ _ path =>
        cases path with
        | step _ _ path =>
          cases path with
          | step _ _ path =>
            cases path
            simp only [List.flatMap_cons, List.flatMap_nil, observationAccesses, instructionObservation,
              dataAccesses, evalAddrMode, execInstWithSvc]
            simp (config := { decide := true }) [execAddSubImm, execLdr, checkAddrSPAligned,
              checkRegSPAligned, AddrMode.baseReg, evalAddrMode, evalAddSub, State.readReg64, State.writeReg64,
              State.readReg, State.writeReg, State.advancePC, Reg.x0,
              RegFile.write, RegFile.read, keccakFrameSpan, accessBytes, List.map_map, BitVec.add_assoc]
            all_goals split <;> rfl

theorem keccakInitializeAccess {base : BitVec 64} {s out : State} {events : List InstructionObservation}
    (path : Execution base s initializeCode events out) {message : Crypto.Reference.ByteList}
    (entry : CallEntry base s message) :
    ∃ before after, events = before ++ after ∧ out.sp = frameBase s ∧
      (before.flatMap fun event => (observationAccesses event).reads) =
        (keccakFrameSpan 8 16).map (s.readReg64 .x0 + ·) ∧
      (∀ event ∈ after, (observationAccesses event).reads = []) ∧
      (after.flatMap fun event => (observationAccesses event).writes) =
        (keccakFrameSpan 0 200).map (out.sp + ·) := by
  unfold initializeCode at path
  obtain ⟨before, after, rfl, head, tail⟩ := splitKeccakExecution path
  obtain ⟨stack, reads, writes⟩ := keccakZeroAccess tail (Or.inl ⟨rfl, rfl, rfl⟩)
  exact ⟨before, after, rfl, stack.trans (prologue_effect s entry.headerOffset entry.headerCount).2.1,
    prologueAccess head, reads, stack.symm ▸ writes⟩

end Discv5.ENRDecode.ARM64
