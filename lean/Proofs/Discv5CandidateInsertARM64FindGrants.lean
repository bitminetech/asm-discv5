import Proofs.Discv5CandidateInsertARM64MoveGrants

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in read_from_byte_grants)
open Discv5.Copy.ARM64 (writeBytes_allPerm)

theorem find_grants {initial s : State} (equal : Discv5.CandidateFind.ARM64.CheckedCompare) (callee : CheckedFind)
    (entry : Entry initial) (ready : FindReady initial s) : GrantedTrace initial (canonicalFindTrace initial) := by
  rw [← find_trace_fixed entry ready]
  let entered := findEnter initial s
  have call := find_ready_entry entry ready
  obtain ⟨t, run, restored, _⟩ := Discv5.CandidateFind.ARM64.run_call equal call
  have done : Discv5.CandidateFind.ARM64.Completed entered t _ := ⟨run, restored.returnPC⟩
  have grants := (callee.memorySafety entered t _ call done).1
  have written : entered.mem = spilled initial := ready.memory
  obtain ⟨lookupReg, needleReg⟩ := find_arguments ready
  have frame := find_stack ready
  have ip : entered.pc = findAddress initial.pc := rfl
  have codeOne : Discv5.CandidateFind.ARM64.callerCode entered = findCode initial.pc := rfl
  have codeTwo : Discv5.CandidateFind.ARM64.calleeCode entered = findEqualCode initial.pc := by
    unfold Discv5.CandidateFind.ARM64.calleeCode findEqualCode
    rw [ip, find_equal_pc]
  have table : Discv5.CandidateFind.ARM64.tableLoan entered = lookupLoan initial := by
    unfold Discv5.CandidateFind.ARM64.tableLoan lookupLoan
    rw [lookupReg]
  have needleLoanEq : Discv5.CandidateFind.ARM64.needleLoan entered = ⟨node initial, 32⟩ := by
    unfold Discv5.CandidateFind.ARM64.needleLoan
    rw [needleReg]
  apply GrantedTrace.cons (grant_event entry 18)
  intro e seen
  obtain ⟨executable, codeRegion, readRegion, writeRegion⟩ := grants e seen
  have exec : initial.mem.canExec e.pc 4 = true := by
    rw [written] at executable
    unfold spilled Memory.canExec at executable
    rwa [writeBytes_allPerm] at executable
  refine ⟨exec, ?_, ?_, ?_⟩
  · intro j fits
    rcases codeRegion with inside | inside
    · refine ⟨findCode initial.pc, by simp [code, findCode], ?_⟩
      exact codeOne ▸ inside j fits
    · refine ⟨findEqualCode initial.pc, by simp [code, findEqualCode], ?_⟩
      exact codeTwo ▸ inside j fits
  · intro a n reading
    obtain ⟨_, permitted⟩ := readRegion a n reading
    have footprint (i : Nat) (within : i < n) : readLoan initial (a + BitVec.ofNat 64 i) := by
      rcases permitted with nested | lookupSpan | needleSpan
      · exact Or.inr (Or.inr (nested_within_stack (frame ▸ nested i within)))
      · exact Or.inr (Or.inl (table ▸ lookupSpan i within))
      · have span := needleSpan i within
        rw [needleLoanEq] at span
        obtain ⟨off, width, location⟩ := region_offset span
        change off < 32 at width
        rw [location]
        exact Or.inl (Or.inr (Or.inr (offset_in entry.nodeValid (by change off < 104; omega))))
    exact ⟨read_from_byte_grants _ _ _ (fun i hi => read_loan_byte entry _ (footprint i hi)), footprint⟩
  · intro a n writing
    obtain ⟨allowed, inside⟩ := writeRegion a n writing
    have enough : initial.mem.canWrite a n = true := by
      rw [written] at allowed
      unfold spilled Memory.canWrite at allowed
      rwa [writeBytes_allPerm] at allowed
    exact ⟨enough, fun j width => Or.inl (nested_within_stack (frame ▸ inside j width))⟩

end Discv5.CandidateInsert.ARM64
