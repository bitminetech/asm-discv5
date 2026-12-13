import ImportedProofs.Secp256k1LiftX.ARM64.StackTrace

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 18000 in
private theorem serial_stack {s : State} (entry : LiftEntry s) :
    ∃ events out, LinkedExecution (images s.pc) s events out ∧
      out.pc = s.readReg64 .lr ∧ StackWindow s.sp events := by
  cases result : liftX (originalTag s).toNat (originalX s) with
  | some point =>
    obtain ⟨trace, path, _, _⟩ := accepted_lift_exact entry point result
    exact ⟨_, _, path, trace.final.pc, accepted_window entry trace⟩
  | none =>
    have admitted := entry.entryGeometry.prefix
    have tagSP := (tag_outcome s admitted).stack
    by_cases tag : originalTag s = 2#8 ∨ originalTag s = 3#8
    · by_cases range : originalX s < prime
      · have tagNumber : (originalTag s).toNat = 2 ∨ (originalTag s).toNat = 3 := by
          rcases tag with two | three
          · exact .inl (congrArg BitVec.toNat two)
          · exact .inr (congrArg BitVec.toNat three)
        have noRoot : rootCandidate (originalX s) ^ 2 % prime ≠ rhs (originalX s) := by
          intro square
          simp only [liftX, if_pos (And.intro tagNumber range), if_pos square] at result
          cases result
        obtain ⟨trace, path, _, body⟩ := checked_body_exact entry tag range
        have nonsquare : ¬matchingSquare trace.output := fun matched => noRoot (body.agrees.mp matched)
        have exit := nonsquare_suffix body.gate body.saves (path.keeps_code (entry.code .lift)) nonsquare
        exact ⟨_, _, path.append exit.execution, exit.pc, (checked_window entry trace).append
          ((square_check_window body.saves.stack).append
            (exit_window (gate_exit_access body.gate body.saves) (body.gate.stack.trans body.saves.stack)))⟩
      · have outside := Nat.le_of_not_gt range
        have exit := invalid_range_from_entry entry.entryGeometry entry.modulusResources tag outside
        obtain ⟨grants, pos, _⟩ := range_exit entry outside
        exact ⟨_, _, exit.native, exit.returned.pc,
          ((tag_window admitted).append (coordinate_window tagSP)).append
            (exit_window grants pos)⟩
    · have exit := invalid_tag_replay s admitted ⟨fun h => tag (.inl h), fun h => tag (.inr h)⟩
      exact ⟨_, _, exit.native, exit.returned.pc,
        (tag_window admitted).append (exit_window (after_tag_access admitted) tagSP)⟩

/-- Both observed stack pointers of every executed instruction in any admitted
    schedule stay aligned inside the caller's 448-byte stack loan. -/
theorem stack_bound {s : State} (entry : LiftEntry s)
    (continuation : ∀ routine, (images s.pc routine).fetch (s.readReg64 .lr) = none)
    (environment : BorrowEnvironment (wrapperScope s) (fun _ => True)) (tick : Nat)
    {events out} (run : LinkedSchedule (images s.pc) environment tick s events out) :
    ∀ e ∈ events, ∀ sp ∈ [e.sp, e.nextSP],
      s.sp.toNat - 448 ≤ sp.toNat ∧ sp.toNat ≤ s.sp.toNat ∧ sp.toNat % 16 = 0 := by
  obtain ⟨complete, _, path, ret, bound⟩ := serial_stack entry.wrapper_view
  obtain ⟨_, scheduled, pc⟩ := entry.schedule_view path ret environment tick
  obtain ⟨suffix, appended⟩ := scheduled_trace_prefix scheduled pc continuation run
  intro e hit sp endpoint
  have seen : e ∈ complete := appended ▸ List.mem_append_left suffix hit
  obtain ⟨offset, within, aligned, position⟩ := bound e seen sp endpoint
  change sp = s.sp - BitVec.ofNat 64 offset at position
  have grant := entry.entryGeometry.stackSize
  have narrow : (BitVec.ofNat 64 offset).toNat = offset := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [position, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, narrow]; omega), narrow]
  exact ⟨by omega, by omega, by have origin := entry.entryGeometry.stackAlignment; omega⟩

end Discv5.Imported.Secp256k1LiftX.ARM64
