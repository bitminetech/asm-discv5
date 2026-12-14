import ImportedProofs.Discv5ENRDecode.ARM64KeccakEntryAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Keccak256.ARM64 (Execution returnCode readDigest storeDigest epilogue)

private theorem pairLoadProjection (s : State) (a b : BitVec 5) (off : BitVec 64)
    (first : a ≠ 1#5) (last : b ≠ 1#5) :
    let next := execInstWithSvc noSyscalls (.ldp .W64 false (.gpr a) (.gpr b) (.Offset .sp off)) s
    next.sp = s.sp ∧ next.readReg64 .x1 = s.readReg64 .x1 := by
  simp only [execInstWithSvc, execLdp, evalAddrMode, checkAddrSPAligned, AddrMode.baseReg,
    Bool.false_eq_true, if_false]
  split <;> try exact ⟨rfl, rfl⟩
  split <;> try exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · simp [State.writeReg, State.writeReg64]
  · by_cases az : a = 31#5 <;> by_cases bz : b = 31#5 <;>
      simp [State.writeReg, State.writeReg64, State.readReg64, State.advancePC,
        RegFile.read, RegFile.write, az, bz, Ne.symm first, Ne.symm last]

private theorem pairStorePointer (s : State) (off : BitVec 64) :
    (execInstWithSvc noSyscalls (.stp .W64 .x8 .x9 (.Offset .x1 off)) s).readReg64 .x1 =
      s.readReg64 .x1 := by
  simp [execInstWithSvc, execStp, evalAddrMode, checkAddrSPAligned, AddrMode.baseReg,
    checkRegSPAligned, State.setMem, State.advancePC]
  split <;> rfl

private theorem readStack0 (s : State) :
    (execInstWithSvc noSyscalls (.ldp .W64 false .x8 .x9 (.Offset .sp 0#64)) s).sp = s.sp :=
  (pairLoadProjection s 8#5 9#5 0 (by decide) (by decide)).1

private theorem loadPointer0 (s : State) :
    (execInstWithSvc noSyscalls (.ldp .W64 false .x8 .x9 (.Offset .sp 0#64)) s).readReg64 .x1 =
      s.readReg64 .x1 :=
  (pairLoadProjection s 8#5 9#5 0 (by decide) (by decide)).2

private theorem loadPointer16 (s : State) :
    (execInstWithSvc noSyscalls (.ldp .W64 false .x10 .x11 (.Offset .sp 16#64)) s).readReg64 .x1 =
      s.readReg64 .x1 :=
  (pairLoadProjection s 10#5 11#5 16 (by decide) (by decide)).2

private theorem readSp (s : State) : s.readReg64 .sp = s.sp := rfl

private theorem fourSpans (p : BitVec 64) :
    ((List.range 8).map (fun i => p + BitVec.ofNat 64 i)) ++
    ((List.range 8).map (fun i => p + (8#64 + BitVec.ofNat 64 i))) ++
    ((List.range 8).map (fun i => p + (16#64 + BitVec.ofNat 64 i))) ++
    ((List.range 8).map (fun i => p + (24#64 + BitVec.ofNat 64 i))) =
      (keccakFrameSpan 0 32).map (p + ·) := rfl

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false in
theorem keccakReturnAccess {base : BitVec 64} {s out : State} {events : List InstructionObservation}
    (path : Execution base s returnCode events out) :
    (events.flatMap fun event => (observationAccesses event).reads) =
        (keccakFrameSpan 0 32).map (s.sp + ·) ∧
      (events.flatMap fun event => (observationAccesses event).writes) =
        (keccakFrameSpan 0 32).map (s.readReg64 .x1 + ·) := by
  unfold returnCode readDigest storeDigest epilogue at path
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
            cases path with
            | step _ _ path =>
              cases path with
              | step _ _ path =>
                cases path
                simp only [List.flatMap_cons, List.flatMap_nil, observationAccesses, instructionObservation,
                  dataAccesses, evalAddrMode, readSp, readStack0, loadPointer0, loadPointer16,
                  pairStorePointer, keccakFrameSpan, accessBytes, List.map_map, BitVec.add_assoc,
                  BitVec.add_zero, List.nil_append, List.append_nil, List.append_assoc]
                simp [accessBytes, BitVec.add_assoc]
                exact ⟨by simpa only [List.append_assoc] using fourSpans s.sp,
                  by simpa only [List.append_assoc] using fourSpans (s.readReg64 .x1)⟩

end Discv5.ENRDecode.ARM64
