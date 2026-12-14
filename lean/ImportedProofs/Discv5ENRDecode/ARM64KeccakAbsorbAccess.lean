import ImportedProofs.Discv5ENRDecode.ARM64KeccakPermutationAccess

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Keccak256 (wordAddress)
open Crypto.Keccak256.ARM64 (Execution CycleEntry absorbInput absorbAddress runRoundCode
  absorbPrefix absorbCycle absorbBody absorbLatch absorb_prefix savedRegister)

private theorem headStack (s : State) :
    let next := execInstWithSvc noSyscalls (.ldr .W64 .X64 false .x10 (.RegOffset .x2 .x9 .UXTX 0)) s
    next.sp = s.sp ∧ next.readReg64 .x9 = s.readReg64 .x9 := by
  simp (config := { decide := true }) [execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, State.writeReg, State.writeReg64, State.advancePC, State.readReg64,
    RegFile.read, RegFile.write, Reg.x2]
  split <;> exact ⟨rfl, rfl⟩

set_option linter.unusedSimpArgs false in
private theorem cycleReads {base : BitVec 64} {s out : State} {events : List InstructionObservation}
    (path : Execution base s absorbCycle events out) :
    (events.flatMap fun e => (observationAccesses e).reads) =
      (keccakFrameSpan 0 8).map (absorbInput s + ·) ++
      (keccakFrameSpan 0 8).map (absorbAddress s + ·) := by
  unfold absorbCycle absorbBody absorbLatch at path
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
                have frame := (headStack s).1
                have index := (headStack s).2
                simp only [List.flatMap_cons, List.flatMap_nil, observationAccesses, instructionObservation,
                  dataAccesses, evalAddrMode, extendVal, shiftVal, shift64, State.readReg64]
                simp [absorbInput, absorbAddress, keccakFrameSpan, accessBytes, shiftVal, shift64,
                  extendVal, State.readReg64] at frame index ⊢
                rw [frame, index]
                rfl

theorem keccakAbsorbReads {base : BitVec 64} {s out : State} {events : List InstructionObservation}
    {n : Nat} (path : Execution base s (absorbPrefix n) events out)
    (entry : CycleEntry base s 0) (running : s.status = .Running) (inside : n ≤ 17)
    (input : ∀ i < 17, s.mem.canRead (wordAddress (s.readReg64 .x2) i) 8 = true)
    (distinct : ∀ i < 17, ∀ k : Fin 8,
      136 ≤ (wordAddress (s.readReg64 .x2) i + BitVec.ofNat 64 k.val - s.sp).toNat) :
    ∀ event ∈ events, ∀ a ∈ (observationAccesses event).reads,
      ∃ k < 8 * n, a = s.readReg64 .x2 + BitVec.ofNat 64 k ∨ a = s.sp + BitVec.ofNat 64 k := by
  induction n generalizing events out with
  | zero =>
      cases path
      simp
  | succ n ih =>
      unfold absorbPrefix at path
      obtain ⟨before, after, rfl, earlier, last⟩ := splitKeccakExecution path
      have absorbed := absorb_prefix base s entry input distinct n (by omega) running
      have source :
          (runRoundCode (absorbPrefix n) s).readReg64 .x2 = s.readReg64 .x2 :=
        absorbed.regs 2 (by decide)
      intro event included a read
      rcases List.mem_append.mp included with prior | later
      · obtain ⟨k, hk, addr⟩ := ih earlier (by omega) event prior a read
        exact ⟨k, by omega, addr⟩
      · have flattened : a ∈ after.flatMap (fun e => (observationAccesses e).reads) :=
          List.mem_flatMap.mpr ⟨event, later, read⟩
        rw [cycleReads last, absorbInput, absorbAddress, absorbed.next.index, absorbed.stack, source]
          at flattened
        have byte (p : BitVec 64) (taken : a ∈
            (keccakFrameSpan 0 8).map (fun off => p + BitVec.ofNat 64 (8 * n) + off)) :
            ∃ k < 8 * (n + 1), a = p + BitVec.ofNat 64 k := by
          obtain ⟨o, offset, rfl⟩ := List.mem_map.mp taken
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp offset
          have small := List.mem_range.mp hk
          refine ⟨8 * n + k, by omega, ?_⟩
          change p + BitVec.ofNat 64 (8 * n) + (0#64 + BitVec.ofNat 64 k) = _
          rw [BitVec.zero_add, BitVec.ofNat_add, BitVec.add_assoc]
        rcases List.mem_append.mp flattened with payload | lane
        · obtain ⟨k, small, addr⟩ := byte _ payload
          exact ⟨k, small, .inl addr⟩
        · obtain ⟨k, small, addr⟩ := byte _ lane
          exact ⟨k, small, .inr addr⟩

end Discv5.ENRDecode.ARM64
